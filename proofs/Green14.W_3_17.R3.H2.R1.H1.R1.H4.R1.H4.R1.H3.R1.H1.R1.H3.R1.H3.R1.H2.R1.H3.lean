import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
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
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem closedAll :
    ClosedState 279 (0x30001100000000008000000000000000000000, 0x8002049c00e04000020400000000000000000000000) :=
(br 178
(br 165
(br 110
(k 9 17 0x109f527e28c152688c118a28cff0ff45c6186491709e8eb624db1a511a61822e59c6b33c7f87f8d314a564c30c98e314e7f8c33acdf1891b630c3fc619be51ac209f94f1a657ce330e45c45cdf0df3dd6135424638cc99fe36c1171ac45c4689b1a6c98f733c619321173847b9aa1ee1b60fa8b8f73043dcd51ec0c7862aee7099e48c6d89b43c30c624c99c226cff28c354618ff0a51fe30a564c35ec3fca31d66fa720ca18231e1c4598bf2645087536c61cff0f732660c8b8434649ee0cf24cfb22e3fd7311736e61d890df0fb33cc35ec19229451864986304fb0c11be7f8729d645cc50b311a6ac7d97309fb121ccb98933fc8b8878fb16667858455b126d95231221a36c7dae62d23ec75b0610e29c7d8db0a73fca30c50bb3dcd53847d44484c9171d621c6f986afa5e19719229cc31c212e30ceb0a736c0b48fb38c53982bb88704a89f5dca30e316a0ce61ace7f85ec518c91863ed671aa6f8428e11aa15930cdf1fe8b8918fb1b61fe48c708db3ac36268a8a1aa27a6d923050ade7f9361c2354b53dd4304497345c519673661260a75ccff1466781c4d28a318a7f9862ec5985a4db96757c74d430a50a3584559c265cdb11734c89897865c9333c698c31fe7d857ca19b61b628c9f997384bb8898a70a5166bb99e1b6384c338c29450c69a2e2cc0c25a4c1b2ea285994529c50d6737d1b)
(br 134
(br 151
(k 8 14 0x528c130c4b86a8e112619230ca70d51524b9e61923cc5bcc984f2be4b8d136d9719327e1e61861927d9c236db10f35ed870648ab18a63d692f62e6324bd8a51693022c4fb384688ba899395770538798df1465ed3f32625d8717b18650c2fc479c23cc60aee7f82d25ecbf0bf30ce101acc51825082f92e2be5f9be0ab09e428b91a2091284e11852b6af9b68b8bb8618c186732e708c914e7d8b98c32be25cdb1aa87812e798d1169324c29be04d3244889b09b5ecd50508fb1a23256936cf7)
(k 9 23 0x11a36c6486996932e0c98a34d4af9c68793f1c21774d4b09ee6a856c7f8ab5ec384688c53ac3026c58514656d171ee1425ec648ac98756c59ca315f18ab48629d6ba859c6997b6c47b91712e1ac4d4146c39fe2646a8c92cebab266f8284548b111aae89701ecc7a2e2954f38e62c4d4c7ae65645ed3f1ee6a8628a315d2e6bd8428c529eb48eb3044d4324a9264574b78cba7e3dc3324fc34a7abd8a30d527e564384355173664fc831eeb4862da51a62f230cb995d5ec4f30e14e5dc9f8991ee75b3a36a5cc7f93f0cb95d45d7b1ee04198b45c7baf64fcc3b3a33a5bc9f99729e3dceb714042b3a468c919a6157b1a633a53c37c6a8d333a27abda2e4fc5ecf75745ec759692ee12a314ff30dbb1351523346999d0fe6144fc75833a428d5172d29971d6bb875b6634d7316919a2a47592e26a3244d4629fe61b620c30fe37c29c589a62a434cc545c1863acc50c54d4ff07f2ee3acb49eeba8b79170c159c3ac3a96f1ee34d7312eb09e60338d629ce31b60e112e3ad773cc0d6718f359c36c619460db3ec5589f9e630c28c6fd7b59cdf0690d512e698ff0c517729e63cd50c136cf30971821811822ac39468ab2cbad26f83359d10a33a254518b99772ccd33851717b12e1815bcd995929eb488b8ff64c3cc6a8815dc759eea181c25edb33cc3cceb1c657c50c4fc6cc9faba29c4b9e65bc37e63c4b9e6b38c32be6f8664bd9911c2bb9971351c2c98a31f62ce57cdb0bb98636ceb43c2864d4c29e619a6d8d13dd25)
)
(br 158
(k 9 17 0x38c2d2388a936c6782f6cc90a1e137acc9523da43cfeaea64857c25c538f75a4db0a21de57cb39861de37cc93440bf3acbd8d11b4e108b8c0aba344e106d8cf45cd31de2fa5dc32e5f5773bc539131772865cc929ee0ae9820a119d993cca18708df4e464cc7b028baf60fe4943ccb091b24a37c68ab622e37c688bf30459d9303cc55ab634c67a2e3fca36c41430ef3fc50d173cc50cdf1a2428418952ba344c103b641b3234460aee57d750325970a717ebb9de1b67ba4ab487186bcdb186324ef43ccd0f0b3221e648c09c2192624d14d446c4945999e0bf46cb088f2868b8c30cf23626a57d0f051a727f9c6177384f70f702c9d51d54e57313f46c619c20ff1867099a324679e619e30c7b83127096f4e4649fe0c93dc7f98912e304618cf3cceb1450c4b3619cb31e66996a0b53fc2d469a2e077aee8b93215659c5f8b398727e51861862d1730e59cc2afa16728c378cf5057b143514384678db08f33a33ac487d2868b8a75a4df0a51720e35dc779850ff2be758df5f4146384c49fe45c3fccf1a6264b54e4e5)
(br 102
(k 8 17 0x678952d2136bd95f095095564e10234cca5e04394a3252f2ce708db1a6152679e615f33cc39c61022a44d8a70bb8c310e7092318b32e5e4c7abe5ece316736d0f14f079ae61acdd95d09796a26d433545eca91a232650cdb19e3562344bc479772cc16a5087b1262cc6a99e709ee1e60f714f574f31a2b485655d28c8d9be064b264fcaf8648015a4db2ee0a34fcc796f36261c5ec5a4bdab22d2c78d897b325770c925cf30b78a75a42b2bc88710243c204c95dcc33bd25052b4a504588a187fa5e4e45d46abba4a88b8932823fc9198a2725857d02fcff1a63bc5bcad9be12a3154108d1676d433cc516637d7d4e43bc7f8ab58445c4fcab0519fe91855961505430e13540bf186bb8a73fc67a5ebd84bd1727e0df45cab28625c91b861de32e19e57c618db1feba96f37c7745c8e13540b9b3a5d4619435dcff4bd6906185999e36d2f43ce5)
(br 174
(k 8 17 0x33a3fd6715b61ca79462be2eceb2f65640d49be3bca7946ad9230df33c759e60bb2f63acdf30459ca793f11a33c4fc3254f22ee1837c8bb263dc9fad20f759cc39175ec4d451867af63e81be5197b23453c9f8df5a58921e1c319228d972ee59c8b836ce343d1b0b38c92b257cdf21e3dd753543cc7d83cceb33caf857ccf0c3326758bb43c30c558f33bc36653cdf8e184359cf316927e304c3abe6f8d489f8df2f63dc1a47ba1e46887867a9e3566f8f75a43ccc93552502b67f917215930fd9ab67469ace3046794f0df22e3dcd509522e59c3e822e708d521e3bd7729e1c2b398a8da8a32e5042f64685f46db2eb487d17d282ba94537ce5)
(br 70
(k 9 17 0x1621626a4ec8594e4d68c1069a721c460875858b12514c99be9a98a5842b2cc9351811b3302d68b3979664c50e31ee3cc628878bf1ee708d32d5250678912d26f848828c7118737d8912f1c233c8b8df4e4c509c8991be678fa728798e11922ee22c8b9590d31beda8da1a638c7b83cc7bae621eac8da6a86a8ef1d638c64bd21143ac798ef25e0d31c63dd8f2b26a8ff2543c20e24aa012b2cc8a187190f1ee33d99354a51022a41e6778c921e3fc678c10ff14625c7795937c33c0a32e6b388b3cca1a2e1e67195f0cf36225ca29593dc879aa9a83ecc396264430c6f8cf06f98625c3fc618cf5ccc50b30e2528879529784bca318633c4bcbeaf643c75ac20eb28c618df0df2ac91822e37cb128cd350c314698ad93f37c33cd283735a428ac819e698269b92fabd886588950bd97e33ca53565185dc978bf23c9f8619fe33c25e3fd7727e519d69c86186189b19e589320a545c9f92f24616638d0f354e51913c22a46c430d7b21e1eeb49aa09ab22648c89fd3846b4919590ef4d4c521463c9192f07992f63c1858310f3dc63d692ce18a3857d6cded4959d)
(k 8 17 0x1390e3304649892ea22e3fc798c91f461cd59c31d628c2cccf0619de33c33ca90bf2be33c559c26880e343caf99e30c5f8799ee7096a1de2f29a80ee388cf0c2329521c65a98234c5c85dca79c629c4d4db043d754d42cca9324324b51f5250b98fb1d61f4779461c23fc6794f1de798689820de8eb4e4c987fb12368c49397542ce312cb98756d7537c25e648ef0679693244b9be2d259c7d8679d62ee7786f8eb25e3bcf30cb90e59ce11b43ac3acd11a61f4b5494c5051a72156368d8979304324598ef0c31970fa25d2f1de6883cc4b9de33c759a60d62f265c56d6729e4bdf50c392f30c7787d28cac96f1766f8674b98e236665d1b0cf2f23ec59cdf1d63bd39384c55140fa4788b87d0ab07d18aad985326bd861d5b19730ec9a8a22e2bebaad26f84d8c51b634c26c9a87d3fc45cef0fb1850fa315171872ce7f94f37ca301d637ca32c45c8910fa45c2c46f99e628a94bce5)
)
)
)
)
)
)
(br 159
(br 91
(br 135
(k 7 15 0x18e19a778dd0669de6d8858ff09b3946a8dd19e06b1ca628dd3ac930cf176354858ef20c2fe67825e46c7760c729872d633cff0ff0ae18a284c9126758db06298342c6d9de5181accb9890bbafe65ccf28c09b126678c5384bb0cf0e61315fc399af1ac519b6125272c18db1267583f46699212e6d9deb98bb86d8d519e72830ed797f1426e95d19e434628e53ad23)
(k 9 20 0xcf4f4469c6156234e51fa27a3f4718c119e758d504955d0a32b28693d0a31e67e8858f3334df05a88519a7f8f338402e42c90a234b5aba204a1ad2668c52b277823c639e60fa2c450ae64bc60c6dd7328c26c7795925e61cc508518a5a9d621620c4f90d1a26a85d8668c53bc6a8cf08d9815a47e9be0fd24ca19d6af9922ce2cece92f2da19d2841af2848511e758324ef1be294cd16a384b383bceb1be42cc51c67e86688f1c636c3f4c526259ce503244b98ab0837ca1172214628cf12e798e31913ad0d05a9c637c629aaa08b484a8870b633c24c3f8cf0c725e50c6b07f32633c772ac13d25e558c931c678a1ab24d828633c3f906b389b17310637c7728cff0a18a1254b38cf27a2b22ce50c6c4a2a7a5a4ac9a228c28c349827f9c61315cca18a31c32d657cb39c66d857c258af85b18cbba860fd05b65c2f94f60c9304f992192b98ff1b6518564bb8b657c6f9c6759ba0fe24c688eb8a326c17b59c3b9ba26ccf0d12ec928ac8a32861912c4b09592863145a8c8a4a6486e9ca1256dccf3ac374928b1172132729b635460c2866e8b50db3942ecc69aa189375392ba31a36cfd59c12a1e4d50e51ba6db0e3566c43c84b95d355770dd2ba2145a8244bd9693549506a8b65a4638b50b5494b10dd2baac81324e4e5374ae9251aa5a4db1c405d95d16cd50d5172608c719eb38b686bc395391ad7b564139394b4b0e6dbfa06a90a34472a1a5742ba589fa2d2284db5e45e4574354609fa33a50cdd36c50cae97916a27272ab2d29c62ba2d416916a58982718c519e36c669e60b531c468db8c533c6d826c479b67e84685e4468791b66aaba3f4e342d23)
)
(br 99
(br 102
(k 7 18 0x32e9294610f282518b33fc43caf93d46c7190b3842be21e66c2696d42ce13f447846cae939504575690bf16a7183f95d48c679e612a1fa918478a324657ca128211b1fe9283d8b114a284fd1e66482986712a28cab36c42cd107083a992504f31fe42cef04a9393844d810e5743c9122a4509b6324fd3741c242c42c6ea862fca30dd24642c478bf4e4e50529fa17323643cbf09521a26cab16a708db1ca2c4d5)
(br 156
(k 7 17 0x5a87d2ba030a5294269459cb543ca09c2314fd03150b2e68791b15d03b9fa919e62823ccdb3541faa08b539414342c7f87fabe3ccb50e11e487a7a27a3ecb383a98228c05bcfb1c54326414259c4bd5f1fc3ec9b06d50c751672862ad1b19b2ce0964f4b68ab264fd0fd28c0fb27aaf9432642a4fd1465282de624fb1d64c844946729b60f209e9524c959294728c525e28ccf0b3286314294a18c528c758718931d67e9c2354dd)
(br 84
(k 7 20 0x9e8664d797934a4f47506ccde9f64f52509314e3a8598a10b31423a8b13ac368508753cc46c358b3294c91de38c10e23cbf1660935e43b8c927a3a9413845c9fa03ccbf166708c11a252a1a1a2304950649fa0d211b087126c38690892fcdb1923acfd29436c4983123e9b63aca50fb2ac2949799e4c87d98211b12606ca09871d64bc9912f3047092a6e81a4679ba3445890b1de3ccc5)
(br 48
(k 6 15 0x708d14f424a624e1434a294a14a0b786f10e64cdb50c978cf26419236c751611fe4a98207526ca3046c7128ce137442c166a090f216708dd1b66a812f3754319e42c5c932354e5)
(br 57
(k 9 20 0x2b20d67dad628cbf9ba38c778728b99922fc77828452a16708a28c48a32d6cc9711021d527a529ca6d9fa1fa394344ef06e982394ff0c1132344c950c61c518e50ce8c52be504559ca3250b0ff1466da5e3123bc3843ea1a27a5a8c53cc4341b62fcfd21ac49311ba5ccd50a78708b11a42f23aada7e8754fd4944f40ae24c539466e8db0dd394ff1aa1fa4f43445598739491a160ff2d66e85fcd586b32e7e9b6494fb0fd1a23044f836a6244f9ba284588b09827e92536c1fa434b3a1e709c601f8b52827e9c6354709e61923f4799dec981f63cc7795f246dd86a9067e8304db1c23146a8d15b4384528b51a22b272a7a189262324f31ca3ec688e34344943bc718db5b465ce395b29e34a645891de1ab36636d910db1e69786daceb688592325e3cc77b761aa419fa1ca3ec688e34342ce30ab59f61fa3fcb092543d3d64ded0fd1020d537450b121e63553112f29e59c50d311435cc75d897543545a8a1282f69e10375431e6494b39f61c63cc6da7a2d6ebb321aa4bc3cc6d8ff3ec6e86d96716224c53a465cc4310b0db0db3ccfb0ff374b986d97348dab19324608f1aa728db24650d0b0dd11e3446085fcfd36cfb07e9b6384e30ac895374689fe12f27ac49313cda576c2be5ac6b24616148caf96b36c928918e10d51fa72a161691b63ecac895374928e53fc494728fd3bc48c779411f679ade038d0f192868b527a708db0289462864c9ca051895304ff21e38c4c857c9536c709bac080c91362c4718ea6d8ef03e8c996b2fe1a47536cdd0dd192708588e11727288318a7e8718e121a31525036c7d282324709fa314f305ad232ce12a5f90b192798dd3555d)
(k 8 17 0x57cdb1253fc57c72a163bc36cc19d61ba434081324729b642cfd16716d5ccc124a355230ff20c19e918fb07da8618a2547fa8ab98ef3cc1426d87712316f36c4f8f31de648b91c2024cdb3047f8e11d4dd12a19e3cc43ce10fa3747e98a0c92822fcf31ba384d50e110f0fa434a098a3549106e8b1172314fd3940c91723e8508718a1304858b11c21b648c759923a8589412163845c9ca314fd0cf03a9ba498950cf31441a36036ca110623c751727e8c53cc09936c799922845c8e118a25486a4a0e142c4182d25645f96731523167504858c93ccd50f55d)
)
)
)
)
)
(br 179
(k 9 23 0x9798a394868366b98a34bcbf3840b5ae620ca190a23649a5e304dd24604c8c10e1182324a331a6e878cc932a304fd1ca9785b4c49ba1d712e27cf1864d5b27261d2f20307e1bc4f9e360cb32d619221c7d8d51822cca315d5ccfd01ba599733f4bf19a728284cd1ba39419a519b311223c5f9733f45ccd9a5e7095f43c1fa8795f2869185cc5acfd3068786257330624cbf1833766495f46cdb0eb96b28cb99b308505703b24c419ba7d857c709ba28c669b630a2a492a46304354518db394cf0b314a21e6693d08f4345b47088795d2b657d2533c6082ccb990f08510e648a302590e28c6498233cdd03756d32e57d0f146669b612f3225d8a319e50ce53fc46c30664c575bb3f4bd95f2869182463788f2367e8a916d0964f42cdb332e0c13f46f43caf9bf36c334688918db3a257cd51232cc9f08d97e5e42ec688cd37e57cdb06a9795acbb95f1fa4f8b3384394384b68b32466a8fb18257ccf0878a19469c8285232c23745a945304ff38c29c598a90b319236c5ec7096d28d4107fb6672c3d829db32cc5194317b14636a2054566c31acd8a31932865dad60430e62fcfd1ca6d8bd9973125b4c881e4dd24a5999e7d86cc6d9f6af8d99450588a561ca18668b157c2f666a827f8bf1aa7183759b1831ba244bd8e357d1b37c19a33aaeb665eccb94305a8a524cb782df03925197574b5bc25145bcdf16a628b90aeb2e37c2856f126648c10c53226787e98718233ce30608e33f45c89536cfb0574429465ed0d06aada2a4708d48d55754516a12f3345f84b95d3245a86a4bbaba5cd6b3f54104b8a32da5ed7708695d354f78a918a378db10e0a95b4bd8bd96f314cf08d142334ff48cf3)
(br 187
(k 9 22 0x4799253848c4b91e7291b18210f27a28d1b0315251624f497ae628c538cd966708d506a9565cc598ff39428d0b33c10a62836a4285ec87857214499929782352f14e609ba24a21458412d2f09e84bb2e8d92620cac9ba678688dd132729f60fd14a28ccd1a25ac7288d8574b5a165b55909f16642cae90d0599fa42cc133419a60cfd2c45ac574b593142c469466a85e4d98b097f434cd0dd2ec564c190b344e10c7864c791323048dab22b25885849caf69e88d86b24ac885fd595ac5aca343c0d66e8c121a494fb191504af99e27a3842d486837629d4348cae95f334574af99e928a092517250ca306b21e57c4b95d14332ec18a18cd564c13fce3097849ae628ce110d2f214619cb59fa4e44c4d52be15f574b5a4602cce11ac4b9fa4025accd16b30a25c989aa859c65f83f4a18a3306978978a191e3062ec608d129c5646089f1dcff17e1821ba9c868a4a91850cc187e8dd18a1fa2a4b1302f08a188372c60c7da369782fd251fa50d231252e6204ae9fe6481f65a8e521a9e851ab24bccf3ac61ca795d09eaba664c8ad60b5afe53d5d56461c15c8d90d5cc184ae82b90d5ccbf086ae646ce10b4aba46ceb0b119a4bca93246782fc5c9aa314758e112f12e6145a99233c434ff1915ad410ff2360d8ad286945314ae8bf0bf172718cf3ec1fa50cc195925cae860ca78b92de2ccfd2f6314d51d6919e61c21d6648d10f31c257c1993cc5747f8934956932442c70a1e504cd0f314a3fc43ccd2d6628b58c15147280b993d3244d3725ac10acea82669e63ac558e53f4ef)
(br 195
(br 75
(k 7 15 0x3261563549e8fb38d0b1666f89c9253fc1fec99b323c3f45a8325830fd6b4a2ad2366354cd87e8cd3f66cd835047d9e61451976ccf33ae4f57f0648d55cc624f32160fd36c6490b1aa10b60c60cb33666f8664b889517e6a8a516a42c6f9e6a2a5e1813a26cc4f45f8b11aa719beaf923)
(br 59
(k 7 14 0x1f6708ef1be3546b49e8878529fa668ae9aa2821aa4f4c937c1c22d4fd18a394fb05f9be77a1618316218356ca285ad8335aaead25f81923856921cef10d18a3544d9850d52e65b43f4cd322b5a820709fa435913ecf305d85dad627c3265d8e52acfb060cdf1762d5451ca3350b0b0b6660c16f0ae264b3102c18a3324eb1aa21a1935cd4531279a5e1de37c30252a1632497abe1c642d23)
(br 51
(k 7 14 0xa32fe879b62fe758df05f85b36cef0ef2c430664c6f8836bc5188f1de7f81e4518bf36c7f8ef0ce9066fa1621e37cd50df1c22846d85747586692a43477ad236cbf1412d436cfb3cc3947e8fb1e691823c334a31823066f9fe0bb3fc87a5e1de3047e8df12638c4ca161be6a87d95f36c2ec758db48ca7)
(br 43
(k 7 12 0x25e28caf9c23743f46a82ccfd1aa23cbf36c1c2928a325e7f8928ff12f32417e598988c52ba3f4c92d66a8db3cc19224c918db3cceb18317e0a12d236cbf1f6799be24a514b08494479fe3f5930e31833fc216718eb10eaf8598fb36cdf071a1648d7f0ff1be0df2c27d9412166d95f4bca7)
(k 9 18 0x13d1823bc3fc648db2465181b6928c128a23cff216c98518648a5162504669fe2163ac42ce357c3ecaf8bf36cdf1733debf87f83758318342c319be0bf1727d9412166d95f4bc0fb384ef17e13e6f89284796b09e9665cd7f43c1a4a08648a1334ef072946334df36c43c6e828ce11de3ad250759ba3bcc11971ba64ca08fb0c92d6519be7f85f88f354093146879b63bc5f82fc98a826f86f9f68585cc519c2374394479fe0bb2162fc7da8a6f84c47fb0624ceb4bc4346f8db06f98a3bd251b32b6574c78aead66686d9ad06116277886a620ef1629290d1aa28a97ae6648649892d46cca794519528ace9310b79926e50d5046b437cc909331442c6fa5e36cfb3cc3ac6d8fb1e6918312c08eb3a26ccdf12648c98abe438608ef06db7e48ca3036d2511e304ff24642c71b2616f36cafa5e5fc42c318a30fb1ca37460847a1e146779b61c35ac4797e2c2494bf9d64bc192cb89784944796616c4997e08511e5f8ef334e10575251fa648c13ac24a3bc649fa334db3cc5749292f13e36c879aa4386e0609fec987198f0b11b9334ff1b66f97f07d90b1b3584df05f9f642cdb2be978758f31aa1d6644688df1ca354b10f31833bc87843d8342c919460ae9c237cf307d9e69295f21643cbf15d2621926f8dd2be31a3cc5a9fe48c878708a3216778bb33424657ccd0ef36a53cc49fa514728d50d53746547e8c896d33ab58a30c91aa798bc95f37d8336c3ec30677ad623c5186cd6b246bf83745fb06306519beeb853cae90d3cc3ccd50859e66f865cb79e675c859235fc5fcc094f1be928bca7257dad10f2163ec7f87d8ef1c23747fad60fb1fac995f23c31e8794633a64c7d8a337c21e3acb32e6bfa7a098b2ec1859b661f6c98f32e63663cc1c2798e51feb9ac257d2f21c47)
)
)
)
)
(br 83
(br 227
(k 7 14 0x42d7f18f50c564a1a466ec43ca098f0cf48d9319366c7f82ed4318166d5f1311910ff246a18afa3664dd30fb286f3850de72be9eae61b663c63dcb2466ed6f020ccf3ec718eb1263bc66d0f060ab211b3266c48531249460ae65bcff11b12636c1226d8eb50c50c6dae6af81e33245c9b67d8e50fb14624caf91b43c394669fe2be6fa5e0fb0b31c687afe5ec50d5f42d97)
(br 243
(k 7 14 0x1b71fa3fc85832e6fa163ac65caf9b624a16aaf88d8bb43cff25ec18c19415ec06e8b53fc6dabe2fc8792f60db3083046c40906344df1c2cb812c858c137c5d8eb1ca1726d9f60df1b628c609fe0db3ed2f374644b550c2be2fcdb075a7a46c7d88d9b66786d94328a97ae60fd3743f4db28635523)
(br 251
(k 8 16 0x918e317e72cdd83124c5850df1b63ac7f8b55e42363f5a53126356d57ca086e8e31fa50d2360c57ca08fb19e48d6f067b6670c31e758d128691891b06bf8d998364c14646ccf1f6126758bf0d9ac2244db24611b36c1226d8bb3fd835cc4bc236a1abe64cc786f8ef086c197304f446cdb57d4332623664c31e4287124a6d8c15ccac832471ad2192b98b560cff068b6664cb995f10b3262ccdf0b995f1be7e89136c71bb61590dd60cff1732be678db3ad97)
(k 9 20 0xcd272494729fe10b1466497b28257cdf0c12162b2678e53ec25e494ff0df3ec8d993146244db0928a31be669451ca778718ef1be4bc1c628cc18db49457cd99834e4978df3fc430af9fe42c7d86d8cd1aa2d4b90c0ad25eccd9416f46ed896341f6286494af91b3fcdb2f61fe778fe1663ec50cc987136ccdade0991c27d8494fb1fa244db0af8c53746aa360dfabe4bcbd96f50c3eca19666f90b0834166250f1c6ed837c37cac98a2e4609fe2fe37c5199e36ceb18321643d4f0fb1c63ac19a0fe514c93bc758498e331e5f8af9f6374db06b49eb2ea188db3611b1826e8c90bb23687b0618f50c1825b55f336c1ade1923341d66ea361d636d25182b99fe0469461ba46ccd11b1226b4db19d2629eae653c5cd6f0df376af99e18333664d5d28a50ca08fb18f3021ca3f583336af8c7a9e8587d8ff1aa37660caf9c618a57c7e9d618338c6e8a350d236dc1f6a18bf1de06e8db46c28c758db50c60b7e08db66c8ba62e643d830cd8c15ccc1ade7f8a18589d636d2314121e31e50d7f29e858c9848ce3146bf96f33c2866f87d96f3366cc0cd21438a3662421451a4a305733fc1e337c286518df272304dd16a7f94160c46d0f0d9b1e5bccd99e1e31727d91b0fb37c6790f4bc6cca194f0df60d0b65e1710b08790b2861d691b6628248cc8b266ed7f1435bc1b31b69286e8911d63151b1827f8708db19d4f4c899e36650d235cc5b43fc8dae66ec50d9b57c3f4a183ad69282374db0c11b67d55f10b1b63152360c15d28a7d8eb282678ef21e2b20850e28d993312286928c9b223057314323664d6f3fc36ca18e357c1de6db060db3667d8565b3086878394669592826d97b3fd2f0d51ca1c23bd0f1f610f5fcbd95f6350b65e07)
)
)
)
(br 59
(k 7 14 0x2cc7986a95d19e1e6204df09298a25e7e9d63bcc90ef1ca55825e599d642cb50709733ac678ab3741e6314978ae99eb990b3ec37cb98cf57c42c558c90e32e6678fb1de0835a47d9413cc32650c598fb37c138c8959306718ef1733ccff0c98df3e67f9cb06441b38d5f13e32655864cdf2862550b1e628627b8e53c97)
(br 51
(k 7 13 0xdf1ca3cc6da823741cc558db1465cca786f8cf57cfb0af9f6778eb95b21e28656d8f14357c0de6d8cf1be3bc18a6f98d286858f310b3ec43c9e8fb0df374616cc19e7d9b30b7a828595f0d51a2244610e543ddb10b53c97)
(br 43
(k 7 13 0x1be719932e67f8d503fd912b27199e1be3350b0878dd3342fe37c79ada5a4c90f323637ccf0d5344db09319e21663caf9c62cc36d4313c0a6184ef16638c798798b521e7f86fa9ec18598fb2be11e2b6239b62d25047d9e633d2f0db19e1e636d730ff374758a18cf25e3cc4f4a192f1e636d7315932633d4f075a8624d5f3ec50c798518ff25ea0850cdf2ac1466f87999353cfb2be4787e846c6f9566489332618a3344c9395cc324f33bc87)
(k 9 19 0x25e3ec878b999e38c36ca09731432b65052f3cc25e6f8294ac9f65056f21e858d5b1e2e643c67abe1593cc979931913c663d43046c33543374929b6394778ae9e6b987185b4c93cd5b0e31b666ce191b2e6af82192f1e6c19fe0cd085344c496d36ceb92f0f333c50c6795d5cc37c8d8e31de3cc3cd2f60db30fb0fb12623cdb0afa3664cac9432fe60ce305a969106648fb3cc28a394ff3bc2718313e37c7788d99333d4f0fb1fa37ca18718df286c78ef06dae638ca19932de7f8322669be4f40a620cff50d5f0c99c62cc37c6da868586d86d9f6504f371c3ac6d8cf07e9d61fa3ccdf20c4bc6d91e041ad2798db3bc19e3fcf31ca1e614653c3cca7b06419be1aa3f4db056d9d18a7e8e53bd4117307e9de10636c759be648d99734bc478758db50c5aabe14646c5bd2f05a1466d8cf0979d6131142334519be314ff19e354833740fea18b316d3cc4bd0b04cb8646c7992533c4f4978db0f325ea195d5cc3ccc78cf326a782164f4df1b6a1abe7d90e25e46c53cfd06a99a728d104186160c2be60c6dad2a188d9ba28660c6d8d52ccdf0609b642c5a8e518a7d86f99e31e32236d5f11b56cac98338c2ba6d9b31fe3662d26f8db2da6486f8db3ecf30fd19e5cc7987e8eb2cc3cc6a89510b1fa3946d966a088d87f9660ff2cc518df1fa3846d9d66e87f8d521633d5f12f0c51fe4bd410df57c8f0db0dd1fa5988f0979be42c6d9a21932e69789ea3637c7992533c12f336ac8cf5fcb995f314fb21c47)
)
)
)
)
)
)
)
)
)
(br 162
(br 110
(br 161
(k 8 16 0x6d91b0214951b616eb7b064f4ac842977644ff183191386bf8c8aee1cb6c4b88648bb186c8ade32e5b4bf9b75ed2f1311913244b8da9c27b8dc8cb8a72fe25eb79673fc19235ad66f837a30d1b064ace5c4acaf67f8d29b729e5dcf70dcace5ac7b9becd832e2adb71975ed2f1833dc0c15ecceb2e7f862d2f5ac5ac7bb5e0f39975ecfb193236326694728d16749e9913fc3266991b45c15914635b6e7baee1cb36e324639d60cb9f63ac63a5ebd91b0d12e26f8f75fc22e9788d9b608628cf753c1f636c758bb9835c4a78df2dc7f8a10ce9eedf8e50c31b616e394b89fe53c6f912b7ad231a5fccb9c332a5ec6d8dc8db1c23256f3365dc1d65b91b2f628460c9e9591eebb84999b31e36d9319d1525ecc699359c2ce5ecc796eb79fe0e38c9aceb79f62ee638b396d14e2dc639b61695c42dcd597b65cbb8e5ade7ba5e34d73)
(br 167
(k 7 14 0x8b8db0f228c30e3ad9330644c09b324eb1ee4ba5e19e2264bafe167226c98d31e537c7b9b75ac3ca2ac54afa5a44bcfb19359cc58c52e219e4bcdf46c5c4ea8e31ca1c6548c50db2d669a6217746c6f8cf1a92d25dc679135fd5d)
(br 173
(k 7 14 0x989c6101b0e65c574c898f59c599fa183226c38c79872feb3a7215d3f4d536cbb84e56b2fe0d636cc88a92ba7089e8e146c7299e18a5b430cae93d17e2fa6456746c1dc234d4982564a0a727f861c8d97b44c5fc2ba4386b366b38c52b25ecff37c1fe6085f96732631e6f8cf46c1933c6c18b336c619fa56517)
(br 183
(k 8 18 0x19e3fc758d14bc2822e24ca5ebd86d8c722e1665cc45cc3192bd9821934bc89827a564cf1feae8a90a94c42fcc35ecdf0f72d2674c69733543ec7f8438c91aa45c6f96b30c1973ec649cf1b62a52f17b31e7fae6326675832dc4bc37c7f9862fc186324df1aa899831e50f2fa8ceab21e91ca44d2f5ccc50608a513245c6d85ccb706796ec89b92a42dc6185290a124608c93442fe305311bd6a4d89915c52f0262b9a5e44cf7354226bf8c319d31620c4bc6f9865b87f92f2b2628a95ada505646fa728b8db1aa698ce8e587f8fb5cc398d32dc6195d1aa708c893918226410a35591344bfada02dae5bea36c325731c2548835915c52f06b18a354698c318e0e62cc619b68b8c18b33dcfd)
(br 179
(k 9 24 0x32410a7e8648d1384db029c609fa2dcdb18e44d2f1b50d143c698b733c1c28787e8d534c67a2e25e2dcbd84bd975cc36c63a367f833c6d91322e46cb708db3a708d51841fe45d7b18a0b6a1ebb8c383850f0d345c62ccf1fec99af2f6da83150f2822b2de98611319736a4f4b6b728797b2fa8d830d0f2261fa6dae60e32263582ddaf5ccf766406d8b72646288210a0c9b6a678b71864c8c14f44ab32ea861dd110e63c21cc78bd946332429c26a46a96d0b534cd10186bd8fd34d171fe72a720c11f6324619fa3145b86a99e3263951719334cc387e9ee4b822631d2f2363f4609b62dc1b6235b93242e69787d8b31b68d8bd8bea369c9fe09934d171972da7448b889a5e1c634cb733ca9060c709732d6c397b16b2b22dc5ccc964cfb2260f61925489506ccdb13e2546896d64d6b43c664c88c98c33f4bda2e117226bd90f1aa6784a9ee5d832430c2299336abd9912367d87f45996d1972da7d9862da3445483f8a92cc439b6021ada394991c208538472946354cf43c0a9324c10851ca5184bd7b2dc2f643c6b1bd16e61a7226264c0a462ada5ed1b3fc3fc33cd516d4e40e3366358973457f1fa7bb6e1315f45ec698b31971fa4e4c361c0bb61cb71aac98be9590ceb225ad9306488218b4bd9161d130678c91ac28cc326230e31a98b267f87e8450d8ad65f4d12e27b8cca362363043589f0a90b697b1ac4bb2634c7b8b333c1937d4ac8cf20c5ac6894646cc93ecdf0ff2fa17d37ecb87b8df21e21eceb660a2504f48bb9e1804f29fab583b26f4f2b2e6cd0aad62687ac6d9fa1fe37db374c094cf06d8c91fee98b999e9e8674c999b5ac37ebdafa2d68782dc7ead67b87e8c916e6d82f6b59bb5f5170629be46c9c9fed486cd9d0c99952e6bdb5261dd107fae65fc8797d5655d)
(k 9 18 0x3a662c2c8fb0599fe3ed711b61ee36c950711f60b68fd31cc7bae6d84c87dbae354cf64c324678d50bd9f63dcd1070b3a354951710731462ccf714e2dcdb21419ed28fd02dcdb19e42b2e75c70cd59ee16e6ad8725c63c33a72c9890a19e215d765c33c7f8bf5dc36d872f617b17e7c4c98e23847e98e54854829429453b0e5fda52f67d8db2262ee2b21bc4993633cf72ec0db3ec638689eec381dd0f1eed59131591f661c6a8c71c73162ccdb226c983dd0f32661c8daee9c833a152b68ee5fc1523b93d13165cbfaf62ee2da4e44ab322a51b3ec6391309505bafe6bccb98618e65cc91c60d16d4648bb8b7152394cf17716e2ecc30e531d2f12f2fc60c50861d2f5cc1dd6d26262cdb069b2e61c728b744c36e326cb8d36746745bb1633abfab2878254c116e3446648510f2f65486656d2e65649eb262b236d5d0d7b525b4c98bea7a9c831c6d88765c9e98f095152bf8b492f5dd1b3fc16e5b53d0548db9a25b86a8cb9fec3a5e3065657f37c37cd797d0d346c34d0f1131bec38cba62362142b48cbafa6a53d0979136645f468b524c56d45c05196e35982182b68e11a92b2528b501c63eb2e2fd8b16d2cc7d838c899b361c72cbbada35b3210a2eeb68b70508c12db009761829c9590214a51922d5a50736dc2d4e12da6889c8fd1b5731691f666444c71b5e13d4e46a9c20ceb32c384f5736dd972f64a85657f22e5dc354cc9b361c12a564b4b16e782359d38430645cbbb32794e89fa33a5657b0c5ad23ecca9874f42fecb9bd1733f4bd9176a55d3dd6b)
)
)
)
)
)
(br 126
(k 9 18 0xb79772d67b8bbace0f314a2dc5d81487716f2cc529b6c9a5e56c117674d69b5214328a51710da5746398222e5bc5f4a504d234e50e52e42c44296f1be4bc718a53ca6a861cdf0eb394c502de6da162865bceb04512e2c45c8c513679826ceb1b542c628f31aab8a5e0812e2b796b10b146a79be14f30e5dcb996f1b4166758ab16e1426d8df33a408508810a32cc5b8b95acf70b99b62de6f9de64ad203adb52a46507b8eb1e62ce5ccdb1265f8b72141672a56d1d4528ce8a796756c5281bc7d1c25b4b30195a92d2508a70b48eb4bcb32041b637c75a5e31c53cef26cc9051bfa5741ee57573674f28c5ada6a83acad96916722e37853d692b68585f8c928cdf18e0c33cc6391b2e66a98a1b631c2686a4ef1d642c5498a72a8204336cd78b91ca31475850c59aee2dc518870618bf59c1433ac598a5325b5384294f31691d60b39c23aca52fc5b8b918a728608e11ca142619b697825cc51b61ca0db64d4f2f619253cbda865fc6749eadeb486d96616f286649d66f85bcb598637c518f30608975bcdb3bc0d2a865bcb9a5e2acb58ef1be648574c116e384db3dcfb0b3aba5bc59c5990b37c2fa468c50f331e21cb59920a32ba7598636cef14103959135ab4972284191284a1ad2708d518f314204ae93d26a3545c8c52cd1734c2e66e4146b38a52d653c1b459ab6c383bcce86d2d6adada6d86384688535a325690e30c89671d5991021676755d56c644ad9690ca529c204d15b17325c5297e23d9d15b326b687d1692ce5383266d90b2e64c8c92ccd50e314a2dc5984c88d0fa6a86a8b31862dcc992e27aae81ccae98636cc995272825c599ca628548a796b42c5b49a9711351992d2b59712ec368a936c1c636c7d0621b4d53050f)
(br 158
(k 7 14 0x4c84e4778df2944c837cef34d7d0a51be1245bc08b9de528e26f97e03456b2862e4df45cd35a48781433fc8786506d5d45c8c13241367f8cf344eb10b1a23dc7f9c613930c858c717e34c879ca326173286b4ade56c6785cd2f30e59cd78c99b134d39384b5)
(br 174
(k 8 14 0x3fc3bc8b96f3cc3fcc1959037d412e6b38ef22e79b3a1a645c6783fc870ccb3a5656722e6f83fd692823cc9896eb5859d9d19e33a758cb9132ee1c2b3ae61673fc779175651b07d9412b66f85e4cf43c758ef4e40bf3ec589be0fa679820cf13e2cc5bcb39be1828b91a1411b68b82d636d5b1b45993143c5acf7254234a79170cf43cc514f13112e19e879ee324504f31be3e9aa07f9170fab4b3a26411a8781f48d5ac45d413541172ded4a825cc7357d4e4e5)
(k 9 20 0xb990f104e11a617317359cb11b41d63bcc91a645c6f8fb56434c718f70d321e37c628da6a8450f313907a708c10b9a8242c6990f1c6384d52543dc798c51732b22723bc9512f19e43c718f71be6ab325283ccc98bb2cc5a4124b312a2de7790f3ac3ccd31822ce678ac9412866f81b46f8f73246983dd6743cd56b4408a904c4b99aa4e50f1771d67da6a09791737c6a84c46aa2e69ad225e4e4778df0df31464ca91327d84bc758b725c54a1e7284e4608f31f419e2e463a822d47d8124fb1d633c5f91a2826f8038a5e28c7f986469f6a19ca0678f0ad6234619c642c5b8d31b6132234e51c287814a478b3734d48cf3ca0e32dc4d8b31f43262cd6b332cea826ab1a1393843e88d16b1926085483256f3cc9c92f29e3bc29e978ef3441ad61cb799715b5d4608da14f2ce418a796f2ce798b31467d8cc9a91994e54137c0fb084249be29e5183f9ab46cd305895937c4d56f1cd4e4e1085b5a5bc37cc11596749c8698698df4e460a6a1e635a708b24698a0d321e5889c9522945bc978699691694bd9d0109beba833da91f61be69a726286a52f2ce36cba9910d118e36cfb21e3e9cabe850dc51825bc43cb99171a69c89a8d2b325046641673ecdf1ad3cd351b44d443d992f2de8326d49994d4548d11793321de878708f2504588da9c833c758f317e28cfb304c517b2de3dc6982fc55aee4c431e6748d931326b3836ad656c644d138c3dcdb09796b0c256c6d3850f0df176695413556d)
)
)
)
)
(br 167
(br 174
(k 7 17 0x7b8df0db1a659c7b86ec62863a466a5932166a9e617e36c64d670d69b657ceb96721e6aa361233cc59cd49594946087787d9bec480519796d492b0ec997f1be648759c256c0648fa63a46609fa1e6384758c12544c418e45cb3987192798e348c37c7eabe6a82346f8c55fc5f4fd39535)
(br 141
(k 6 15 0x2da3267ea823ece98f322650c25ec996b0eb1f618b2626d99e43d97075a5ebb8c72de45c6f8d683ecbc8a31dc4b8bb4bc1dd4318a7ead21b6624b39171920df1b66e8c889518ab48c89f6a19132b20c53cd2f6045a525)
(k 9 20 0x6d8e51c6334334a09e6286286c88a09e61caaca2e44c3f46d9313bc67879a5e28234c9292f10b25ea19130d9943226cb97f1dc38c798cf0868628dd176394831467da5e1315ac1ba33c7286796e7d9134bd9764c2866d86d9f642cac8648b71f619e3f5934bc25e64d973128992e1e666c67897b2e539be1a61934bc30925324c68ef12510a6787994125e24a4354307e8498e53ed2f1e648d932dc19edb94e0314c91c2c98f34bc384ef5dc4346e98e7586cc4b8c90c931a26d43354608a19e512a7d8a19e512ac48bf14306a8c91b6a19934c450cc992e0a34bc36cb59931bea1b121aa75ce137450cbb9710810ca869850dd3222fca09856343cc6f0db1aa0832e2648b917e6f9467e9253dc24a3cccd1b63dcd690d0db0b59b65dc7990b3f460c798df434fb16b34c694b48972ee6e86e8c1b4a21c40a4616e306394df12335445c759232167e82da42d8320d2ee69923584bf83ed8321648d4325c11721633cb71be728c90cd1a6324b89fa40842ce518a77a820c196b36c758c519a21a36c669773dc7290b1dea18b58cf2166f8b491724642cd54c48983f8928f32ac394b58679d644c1fae884a991694f321691a6ab78928f31ee3bc6f97f0831a63bc859232fe3cd412621b648c1facd8c531648d7f0ef3cc0f73550d1e6c281467e8dd3124943f4728c506f946709f612636ceb64c2be624629be3ac85a2614e42c7b8eb31279a5e19231232697a1a395315a58706947b9ad3cc3745c8c56250d2de5ac728c18f70dd1fac8827d931e60fd324acaee1a65dd172165ad690e52d22d239466a6245d230eb1b6afa860c916a384f724a394324eb0bc9ad18a434fd01ee3d9fa6498918233c2145289536c758e53ed930bf1fa6245a8c39f6494f322697845c678f31ca91a6ac084c4d51931b518ad69fa4950f)
)
)
(br 161
(br 141
(k 7 18 0x1311d6af83722d49514e36c29cb39660c312e4a8a710e2ac6d9820db3aacb8a32ee59c1d4d28a32dcc93742f61773ed672545998a1ba5ccb39772be66818ab49be13d322648df0c927ab49d636d253fc17f1b6af9910fb2829c8a09735ec605693742e66e95f33457c7da4a638fd0df15f15f2ce36c9e9912e62eeb49fe2ce36cc096934c60caf96737cdd18f2d22045a4db3f5170d32de2da37c4f4668c532469a4a0db3245dd173f4ef)
(br 156
(k 8 16 0x59c64d772fe1b6b79ee06a9ee5ecb78df1de7e8729d618b37c18625ccc99a31c6d9fe3ac326bf8cc9935dcb796d3dcdd50428225d771411932da5dcb3872ab26ac64c6da826e8a089125c59a2e37cd30409890c3182bd98f1be3acb79fe1827785b828d0389b2d66e8fd2de6d9ee7d8624b79ba0f38a759cb79ba6185b46196a16e29cbb9ba39419ccd38c7983e88d1ca1a2564dd3ac81c4d96d19a4d47e81e47e9795fc2d9aa3cc18d304dd1723349a9fe0b38d13557312e2057703ecdd24a3526ab1a1b6354fd05b8c13747e9d6b79ee2ee2043125ecbb9ba3dc798eb3fc394859251823cc344668dd3dd6f31c0619ba3f4e51b66acd318e3fc5dcf30dd2ce36cf745d2305b9ba3946d89e8db0c32dc374c13ac3ac558c13bc1a2374374c13ac779676ac36cd30dd1751b6759be45d5f)
(br 186
(k 9 17 0x3547987e8b71a24f43250d5fc2e4c48868669cabd8f31b624a3046d8d121a7b85dd3d17717748d0d3acff0434c935ed98435b33ec4359b0fb3dcdf13d18a334bd89e8fd0e98ff192ceaf61ca42c648fd1a6c9aee1fa494f73bc6dc674cb83dc975fcb5b860b51a27b8cbaf6b98bd8c71b63ccab0bc96b37c538acaf62fe3acf73ec1f6728f30689f675aee9782d47e8d565cbb8c98d7aee6acd32468b88b9c50ef12e30db301fedb96a9e86fa1a18e36cfd3ac3257757c3ac288d11922d49282ee759925acc78db3f41a23250d0b53940c33acc91e61826d9fa2ee85b4a1af0c94c47b87d8f363cff0628c9182344fb1e697833a649cb31e36ceb18f64c7b9deb98b98df34c3bc6f80c7715a91b67e90d27a75863ce50c71a63250d19a988648688cd1ca7f92f5dd5f0858ff07f8ef1be745312ee3ad3d394d687b8f31be6686398a35463cc59930f72d6394c7aee7ea8210d394066b1a1bcdb33a354b99fa494f748d6f)
(br 189
(k 9 19 0x1bf3063fcb586eab25e40ac9252ecb73023cdaf24606e8c1764d8b6a21a9883cccd37a9280e377c539af32edd8f73359d3fc2d63fc928db8cd3259d3bc4f4919830c1565175dc62cbc8558f365c32aef8c08f31be0c91be988c32dd9737e3dcbc9f61e63dc7d9935cc65c08f1c2325df2ecd28a71ee156c983958132677ce9b2e7d98b5dd2f0f72b24f41b71865b9f63ac798c71ee97865d2f1ee3456b159070b5a434798c92d67b8d166c3dd235fc16a1ace51923cc6f8ef0f34f47b8384868538b31de728d55dc394434c919a2646aa620fd1f6979d6a081a51926e4b714e618e13ec6382ac638a732e978cd3fc17c9e99719a6bcdf0ff59c4c47d9893dcdd0648f33bcd30ab0b59f6654c09bb3160b724a64cfb316bb824a618f32d67db2e9789e9ad3bcc184bc7b2d660c7f8f324a7bad21e63dcb39df0fb18e0b318cf71e697897b1eb98c18192618b359cc19ba31e324eb24a3cc06b2dc52881d73324dd18d1ba1bad28c71926a8f31fa494f748d6f)
(br 192
(k 8 16 0x9e8db1e61fa394608f31b69789e8fd37c4f46d9de16b7d46d9ee07f8c160ceb06696e37cdd06eb063bc668df4c4495971832c26eccbaee0e55dd2f57c2be7f830cb71e60e53ecef1ee4a81ca31cfb192335771a637c6e95624a16e1927daee4c52f6442ce30c669ba394928f30304b89b66e8c90dd1e66693524a7ba461ca1fa4949e8c94bc0b736cfb19219a1b6978e52e2494ff066b22d6ade1825c4af86693d5bc3846685b8cd3952f6ac6b45fc75a6225cc482e2758db32472a5ec98d316f16f2e25b9970c199135ab78869716ad5f0928b7983156868629cacb8434728db3ecaf94e979be0db3f49e8af8db34c649de2be34c34d9345c37466832a5b9891466e92a1772fe6e85fcbbb6a7eae214a0f21b6254c1374304cd17206f3f4608b73250d3dd69)
(br 183
(br 119
(k 6 11 0x36ceb2623041694f46d9f63243949298d334b704f4b7394b68c50439863ccfd0989926698e31a11a7296d0c91e67e81fa2dcfb12e34ce50c94953d19935a57c204b5a8234ccd5dc1f67e9251af5acf7)
(br 111
(k 7 18 0x334c9055b624f4dd0eb3ec42c7584c5691d67da5e070cab1f6e38773eeb489110d18a6bceb57c2621d66dabe05bb963cc9e98d1fa3acfb0b31ca0fd42c798fb20c5ba8219a3ecdd1311d62dc7dabe9783ec75abe42dbb0f1a5e34cc782babe42c8765c1ba324ff1f63123acf31a65383f4b48f3334708d506d8f35a4c91831666e85a47e9b6384fb3dc3621ee3ccfd50567)
(k 9 22 0xeb2464ab06728e117f3c65dcdd1730d11970c720cdd192384fb1d61f6584c34f40c3124dd1c2214cd0b498f312709e636c734468d116209514a6389736c1b66e99a4d4c10649d619270a4a03950b5046a98e09770c559b606d8b7505c33ac1d6625c33cc3046186397732e7582dc638a770c559b66e8798eb1931061e718a344bb16a6185b2163242d4b49c21c716cdb06e8c53242d9d65b86282c4c531e2e4e50618b51d6729a20b73446285d8c930ce11e61d630c2dc708c917ccb9babb83846e9863cc6d94e7d8394db18b1c24c4c983059736cff030c532dc30cdb1c229cfb1973cd734bc1ab2dc529ba169356384b739416e25dc51db324eb1c731c6d898a1604aa7a634dd0733844f43ea5cd3d1c4c79ca33419a5a4dd1621ba4d4669b6609253fd5f0504c3374708609b6195374de9af18e304fb0f38c92dc6192548c79ace3860db1e6868fd1bc3f4064bb6979af25c379b638425e3250d355411cb3065fc16960c7596e2cce58c19b6d7836c3d8f199509899d635696e412e5996a97b860de5056b3742dc2cce11d61691923f5833541692cc98a5e3ac16c268eb136207372ca9614bcdd1991a23ac319926d82625b4dd304928b73fc1d64bcc93cd730b9173169304588c936c3323246d1726a835495152264649038d50eb1aaca8c21365ac8d1312da1af32af49ad634b8afe6e82625b49b354648b69a29a8c68c71a23ad2548c2465ccfd08517348c9796b37437410cc190d2d66396916b4f42da608b116d324fd36c162978b71b6709f67b8d3)
)
)
(k 9 18 0x428f724a3f507979156c181b6d29790dd32460b6e5c45e52f027cff64cc70fb0ac9f65b99b37c3ac628cd3bc344f39ef16e15979c75bda0b8b66b99bd3166ada51b33ca6f492810c97246acb6e1ad3fc324a0b362d67d9be3663546cd232b2324771227bafe35a0cd24a6096b6dc1e664dad0df3dae58c188b2d63edb73ddaf1c30ac9f65cd930d99f61923edc32e2758e58df9592d619ad9ae64223cce1b363c666c928fd2d67d9ee1b63cc1fa288dd3122e4a0ae63267d83742b8f7216c996b3b66ace19be0431eec198b3ad2f1a6cb81ba7b8df9a61ba64cdf65c65d6b45c1c27f8324850c51a2928c103084332e7da5e31ceb0479933ecbb0b90e518a3f4eb19a7787fa2e1e62466bce31f631a664778fd0e1192409b91225d8798c13ac518648ce9253fc7d923122c99ee1d669aee1c74bc4f4374628e52ee978c11773f5b70e52ee3f4bb0c53bc17f3747eb6608921c19a6457f0e365db36ac539170979972dc60c97a2ec59be31d5f)
)
)
)
)
)
)
(br 160
(br 173
(k 8 15 0x2a466b6e978ff1a557c3745a8d518a1de3846e9fa8b8988a313116a3146ab4a33a334c1b6ebb811b1c24187e8d2cba1e21a1a94f4c1a363547ea2e0cea363f4b5a7a3543bd835dc1c23267e9b32f66f86f97b3fc3f4ea8692fe87aceae86e97727a65587037d974bc1ca8b97f37a60cb88deafa06f8ef214cd0d32be6eb3a08bb2e57c8337661cd54c47e863c614b99b621a674ff18e978c19bb61d950af8af97f226d59be1be4bc41b2634c38cbf8ff2363bd0f0fd1931d62e666a5e44cc76cd6910f06d8674b69b6b38c51832da70a1e2f619d134329c23546296d4bc36cef3f43543ca75a5e2544bc6d9af2ce1d66f9fe6e86d98325e1ba48d6739539)
(br 174
(k 9 20 0x62cd9a1e0b75d47f8ef5dc1aa384f70d9b3a6f46796b1b35d5c319d3261b31c6409772d6374f70dd37cfd0cf02058733a62d932d65dcfd0fd18aba8708c519a9ca1eb382e6314eb35e33c204679755dd9d0668e51ba7ea7a226314c1b0aaf83265dcfd4f45ad851853acc6ade0c69ba113376ce9aa0e32e66e85cd9d48cc99fa7b87b9773fc3dd0f091af60d9ad633cea8c71c26a93919304f9ba64c91ad61c6409fa7b8375393fc4e42eef38b31027e96b1928785ac45dcf32e5183747e8e1225b337d6711b0dd19a674c690b37c45cbb8811d67e8d78eb1bb5dcb9a72af86f9bb27a07797b1bec599a4f4bf8919ee59ddf5bda90b99af1772e63ad5f0f31c321e4e5b32beb3b3a2be59ccea7a08791b3547992a4f58506e8d79aa2fe674c99fa7b89e9fe43c5dc6d97f1e731a664c5b5a33a9e91357c32abd88b90f079b862ee314b58d37857b674ee89c89c9be3547b89c96b43db31391be6155f59c1233f5ad27a3263dc6b5232ce5addf5bda974430e44d0f19e1fa2ee6f4d53dc6f8236428711ba9e9fe31665c434f318b5fc3151b0989ee6a8778f72fa634d69953f56f1b3316614c6861d131c6ce8d50c19bb35462a3627a3ea36662d3d18a35471b3a46cfd57d690dd2367b46a97506f2167e8334898334df5fcdd0c69be6a8ce86eafe7e86aaeaaf86e9135cd71)
(k 9 21 0xbb8d49a54bc778f7326b581f4668ee99d35a30a6c4ce8b330c3ed733746aaf619d5ecd31fa1ba6bcdf0e130a354f70669ba17b62d9d04a9bac2b0eb384bc7bae61be33cc30cd25e1e61ee559df25ec68869e527a71497b620dd6b439462c799834bcefb52de861ae2614615775ec3ac709a903edbd6b4c698518a6e8d4a1ab683fc5f8f725e868378f33269e8cd0cd0a52463350d6341c24bd0d16a44b4a25e6150b04f46d9ba0a936d232ee8b8cd17e1ba3544d8b50b51d6408b69a95ccf73f4173324fd18a18a1fa44aee614ef5bc10b1de668e88629b10fab88e535a7e872a7ab7aea06a8e53f43553918a3856743c316de9773265d46684bcc7977326b5831ab6861af6c58979f6b79ba0e118a3bc5fade43cfd46c18a634669ca3540d523cfd38c4f5310979ca75889862c988c3374668d98dd0cc9ba89a5ee286cdad2e20df65d2f0dd615b10c518744c71837cc50921d689a5ece860c375134bcd50c19ca3ac3329e9be1bece8d55d46b461cbfa7a18d112d98d98e31c29eb3a1db21660d2f2e263427a71897b4a21a214649025c59d62cfd5a41d642d2f19a4f41923848b90b4bd8310b13218ab0822e3acb74bcc3b066f8306c5977634ed9aa1b65844bcfb0c5a5e758e298d5a43ec75ada0c94bd773f431a5b8c28c29f633c859314bd731771d63ecb99a609e8df395315d56f1751de45c978498db0c54bceb2d219a664c688b8a731a6f86358b04ab067d9315bc1c522ec2b165dc6b53133ab49ba8d8708bb8c71de7587d8eb17335e5dd170c337c7f9ba354177314529fa2e6584dd175734e54e55f)
)
)
(br 154
(k 6 13 0x3250f34a5bcb99fa11707196a2950f15d31a1b93550f16d2d5671a616a394629f62ba59d7307f91718a395235bd395645bc5d5251255fc6f86a4609faaeabe07f8ef57c3cd234e55b)
(br 172
(k 9 19 0x368494608bf5a4b999a3942d6608b58bf4945ccb59e67b8072ad2e39de3ad6f37c24a7b86744a9e61d6385250e11223acdf5bcc09fe19a0f08ef0e26f8c15a56b2c28b8bf96b24aad84957359c3246e82de614bf99d19d3956b5a4df0674c91a6668fb3cc1923859d2ce34cc0a4aae8778494e11825a836d731be3bccd46c1a636c758ef2d28d892aba87813d6bcc79f964c8da2e3bc0872fe63cb69a528457434acc9b75b4bf98f62cdd1993160c5b32dcada5752543c2eebd838d7743c5b4f722e9188d834a28cdd65cc78f743cfb17d2360699b65acbd8cf374928fe8668d534ce316b0b50cd14a7f45cd8f2845399e3be5b4fa99d37463cd53850f016ebe9ba4957b23603f9ba36d6d18312a38ce143c15d15d1b5744b737492af6919fe10f19a3666e8d53843346a97d5b4f706bd7d5ecc69beb384956d2ce27a35a344deada6e99d18d06f8b7374729253fc778cb9ee7d81b66ea2e1ba7bae61a23ac22e3dcdd5b4628d31aa39485a46b78b39af04f4b50971a6674b399a3546e9c62ce3540a332e8598f664cd0d3234354dd38427a5a8dd1b675a1e3bc6fab69c85cc7d83acb50cd6956d1c2c98694fb5dcde831d7307dae624a61ade42c1c4c89c2b487999317734abe97307d88b90ae28f08d13045bc688df495695ec18b3056960434a38a6eae642c2e6429ca3ad0f0cf1c23351b17b3a616d64cbdade6cc6945a97b5cc3263cd6f0b796a5ed7317b1971eeb9b4a7d8694cb8635a562c7d83fd6d1c2b3870ab67343fd7d0359f61972ee675996945b46d0fb7c44297b5ccdd03b97b2fa2f6b99ba6687b8b33550f4e52f)
(br 152
(k 7 15 0xe54bc434699be3cd690d89893266444a9732d26e8588c93351b02f637c64895182b59815a4cd3a26a41828d9ad1d91be26460b52604dd0fb1ba72aba11322e7287d9c32266d85d4b7b2e61cc18c33ac3346e8728b7987375130dd19a698e337c38eb49755755f)
(br 174
(k 9 22 0x729ab48c61c3f47858312a708c19c6734d28d28fd11a6a8d10cf3142462246d99b6a4c29830d5152898ff37475a1e37c7785ccb395f1d656cd3066432ae67b95f1693bc0b361cdb43cc916f0799733dcdb0fb38caf917304302649720f31de698eb1c60eb3dcaf8c098743c779924287e8c70bb9fa2dccea1e57c1de16f674ad9b32be6f90a10f62c7c4750ef22e1d5770751be3ddb53f41b43a9823b2804650778df5bcafb32b48284654e436c36c64ace2ee30485abed487e838cbfab65a48da1ec099a2be177324ef0fb3dc61c69a1e0fd2d6f08af9f11eed987190f5dc2eef09690df1deb7b324e459cb7ba25d45a4b59676040e11c6bbabed499a9283bd0f19957cc0811ace981495691824a86a5390498b336c618b71812b65dd690e2b325acbbae67e8cf061d893525a451ad6193366c3ace0fd61d7f16b2ceb98c48b7b529c9ee1d3332624fd57c0b39fa5cd9306155b30e7eafe57c59ca32366d8c48932366782fec38c33f4af9920db3f47d96e878604b490a21e59d890d490f1d65b8a34e4ff06197b61c7f8eb0508b345c7fad22263ec758ff192af83dc7fb0e56ca337cdd061d0f2ce57c7b8ad96f2be648c136c758e106756f366b49671891752fe448c4beaaf9be1a6192b38fb3cd0d0df2e63f48785187d95f37c18e2cc718df264fd3740dd5ad172fe5bc6255f08b8d69b51d4b13f5693953d)
(k 9 19 0x38c928ccb4a306db85b97f3bd771ad117161374304fa9d64bc92b060b7394d29b735ae988b86648ba5e62492b0670d850eb34c6b4cb85cc75a5eccb161a9614d796144c5cd6d1d719245c7f9d31a6495775bc1becb97333a0878eb10f6cc71af62f6b781142d9d645c7f90b1c6ccb160ef1a2668549fa38475868869afa1f4e56741c65d4bda1eb3aee17b1be6e9771de3ac1828b90b1fe1febb8eb31624d8317b33262ce30d32eeb99b36bd390c3a1622465c34c45ccb8e51bcce90b3ea6fb1231ebf842cdf1971851ca859fa1a57c4e69853046648b99760d2f0df30e38d251b10ef186c88c135e0891867eb3a18638d7f03dac3976334cb8df30d2f0778e343cbd877b0e92b6618732e1d6cea5e2f6bf8434c5b0ed9a261ca374779170b78dd0fd2ea674eb30c1d675cc33848b8cf0e130685a5e1c692aeeb48334c4a4a0c08751928699936cfd06d9fa728979251a6758cc8d11ca778648ea8d89811d4374ce961334928b55f4675a5087967664548fd5d433a878dd644674bbae68d8c490b1e62f66752f1a643c394879251fe3da6c4dcbca3266243bcc4b0ee98648e11a686b020973f46f91b12f374778d5abe34c2366e8e519a3047e8ef19e87b66b481b66086b13d2ce60d1b0344b38d34f4b517913d2164b91b3342645a8db14a3fcdd0dd354e300ca408b1664db1aa6946289e96718f2ce61454b1225c979ba7e86e8e30e897931e66ccf0931ba7face1831a2668dd36c664614c7ace7e8519831fa979c204faee6e8c5097aee708db3ac77a1e17b1be7f91b0e519d2f25d49e9d636c6fb663bc42c7f8df12f1fe59c6faf616d374708d546c5ec5d8c721ec3b0621e3fc2256714224a21e858ef23c2fcdf2367187e8dd11b3666f8394891b6779a6af88d8f32ee0c736c32e979c22ee3846d9d6878ef5cc0672fe6eaf631c334e51e60cc9b6354629fa0a336c76ce32e63fcdd43d234e55b)
)
)
)
)
)
)
)
)
)
)
(br 185
(br 174
(br 159
(br 106
(k 7 15 0xe11924344e470a4a08724a28c932966ad771c138646cd587092632ab7ace1322461bcc50e203159d2da4e58348c51012a5f8c55a5d71f1504e1022c4760ccbade639e64dc2ce6294b136678b704299a1c257d672961392462b8b337e57c5b9b62e50f)
(br 70
(k 8 19 0xb58cd384cb8f309c8c13746698a1832d657c8d9371de3267f8c9384788af8709f63cccf0cb8bb126bb8b71fe33cb89d69281e6568fd38439a8a1972be64cb09fe3f4e502be5ac5899e929393847e8bf04997e1ad2fc67b4252c33cdd3ec314434bf3cc1372fc438b132486828cd98c39e657cbf2962c4e119e7589c85ac64a4a709de0cf0c9b4a2f21fe4099ad08d0ad2929391fa7290a0e51ba314e11232da57c8786299e7d85f9830c533c8d95f3ac236499de2dc0e146cc50dd334728c18b71d619a2ce5899e928c13fc059cbf48c7ea4a5143065ac42a4a629c233cf31442c259d950f31c23bcbfb0635a60d5f5bc24a758fb0c533cb9)
(k 9 20 0x1f633e2c4db3b22ee504f307f85b9de19a79aee5c5930fb1993362acdb0638b136d390f348d6b07d8f31debb9415843bc3bc708b3ac24e4db0e12d6918b899e1675a4e08f134a65cf317f3265ac878b71de17f2d6708eb33a764f306e8e63851b0868e990a6d53d2ceb08678509e63c5391390cf1e63bc7299a1fa5856708433c918b71c73ac7785a4b0939384678f13cc695dc4f4394668429454f45fc9c8f360d7719f24633c7fa6e366b38f60b59c27449b8c93f45a4f321a1e26a5392c416e7e91b2723365fc919931fe0918c5324fd21a172e89e6cf8514869e61c246c725393ac77b060f36cccbacea0b2a3326a44e43f56b654655710e99de3c43ac7890f48c868304b599d46c59c9eac23943acd4a4a2c2869fe3cc4e4b69a533d7719717f2c23f4434c926ecf83844b9e63bc8d87297732e9cb061c21e6d999759d418347c47059f1691de7add73924dc3cc7f8cb9b730a8d97f60c1b68dabe0753f44e83f5251e648ccd18a37e2dc9b8bc91b3c6c197116d65429d9b5a43344d8a71a23ac7790d32419e6289d132394f12c41b6c183595f0c9ad657d9f2de6386496e2be3ac7799f2969b8f61973f47a5450b739448c758cf1de57cb59610ef2b47f8384a290d61cdb886b2e79b3e52d4171418a18b694b7374694e517910f2ce3bc7b2fe1ca33c19e085324ff64c759c226e67ce99de1ca5b8394eb1f63bd7f5dc246668779b63ad710e51b6afa4a1c257c63828239523112638bf97143caf9b62dc1c2584b70db0c91c25bafe75819a449b6779fa1de3ec59c5b9b619b31c5b8db97f18ec196706499a59c31cc68fd28ac987dafebb8494b71fa31d5f3851b12512536c628cf05a5950fb514fd18a0d5997192c987dafebb8b1494e13cdad)
)
)
(br 162
(k 9 18 0x8d93927a0bf31c6993d0e51a6acad621661cbb837460db326244cb708d0d530644c354db374225312b6cb860c891aa4c41aa4e58330c5a46e99515b6744e59f36c4c4b70e544d870fd16917e70861a7224a3946a86a9baacaeeb5a1e04b192159366f8a1e6191b1aa3cc6da962ee1ca0dd17f354e11e2395590e536c89ad60932fe5f4439c24d54b33c1593950b1b624a67479b06b781bace86dd8535e9cb0646cc981d3744d310a6ead624a3549caee10e0d52f24d4e11b63c4bea721b3234565ad2fa9299eb38494b712536c2dcfd0e13cc15a324e11de2e46087085fd411265dc469fa2b4234b71826e8798db1e292864805f35e65db7674c596e05f1acc59b61af2265bace6e833eceafe5dcb399e6aad60e13cd4b19519f5a49c95933a494674928d53cc678354cf17d0cf354f366d6f3dc18e6e85ed7f32630e5dcbe8708db7c44284e9eeb58d69b31995acc997b59c0e1325593063c4b49a95bd250146639c25ed7f07305da965ac9e8aca4a708494e13bc75aee166494448cb97b3746dace8d8628166b38b70f89665698a494e119e1c27b8db3ccff)
(br 165
(k 7 18 0x3746d9831de1932e260d170f75dcd50d31520bb9465a46a96656ccf9c22b63057b0bd8e13546d8d35845ed7505a4758953846da1a4d4ff1353bc678708eb3dcf30538f7156bf86957f034450b3a56ce11353c4394eb33c674679f617e4d4d082848975cef1ee2d23dcab5dcd983acf73cd2503bd831125f51706a9c22247f830a3146a9c267a1e24a77aee21e3fd7f0ff59d1b)
(br 160
(k 9 19 0x7b97f2c2384f317b1de8d834c599c20b348c12ab7967334384409392842b685962324db042966166708b11d916f35e5fcb31c26489e8e13acf70858b7254918eb0428eb674f74dc3244a9de7e8352429c25b43262dc2fe67cc917f33e4a8b75bc5fce0a6e7b826e6986489536d9345cfd03851719e36cc1ade5dd1b37439e34d610b33a27e870a6e11736d3943436a33eb48eb3cc699390ff19a60c3fd1b0eb22e9c9ba1ba45c799fa2b64e4ef3142fe5dc8998309508bb365adc52fa9c9ba2ce1673159d1ee4e50d6143cc3ccf703dc1667b92a57ccd1626d83a9d60f71d4ef3f43ac7798aba8e79b330636c7d90b1d63bcbb8d98eb1de42d37030c4c9d6cf9670ba9a636ccf8a345c56c4b9de9c89c8ef33eb581ba5b8a3216384d32462166d8bf0b73ac7d8ef3f4e505faf619f5ec59cc19612eab7a462ce43448c86ade6481fa798b732eb791b36c2dcc989896733667cbaade6988999e2ea2f63f53121a01ba64c852de649fa3859f19eb38bb9970b69b317e5dc4a8d6ce8214dd19e2e5675acf717b236af8ca9ab19e5d46491312319e434f74dcd5)
(k 9 23 0x48c6dad6c399719710e67885983246bba1e33e3ad372de0c998e3850b0e143c698f71690c7176c981cd0b0674d9aee72ccf3846aa1e16e57cd310b177384ff1b32ee3847f95f3bc30c7f8daaee1cd36a4357765c5fc6789b6cceb0ad1aa6cc779ee92834c678bb9c2879230e12ce7f8709de05699e34c4aa1e48cd51821aa3bcf75ac34c2fe704cd8b148caf8cf95f2de2dcc30bb98a2fa7299e7581e269450b2634cc742c1a530c6788d3741d4e29a52fa0fb1a6c282d2fa2142288d37434cb39aa708eb0d533a78a1e1860d28dd64c314d331c42d7b3945eccf8a3435171e60ad1d62c4798db13a928709aa434354354dd1f61aa879d51d65b9ee2ee31436cc10af9ca36ceb3bd395640c91ca3fc778d28da99275a4a18e384d50eb05b8f35bc6997b45c123384ad1aa3c50f4e5591fa9a93102de5ac859666992a0ae225350e11872de5ac8d9922fcaf9b616b1b65bd1b16135a5b8498b718616b326cd8c336cfd37467842c589a62d64c4dd394135324e11312f6384d33cc30e6d8eb0eb1cabb87e810a6d9fa4d4a317764c36d1b59c5b8684e50cd1a67e8f11ba2ee9c8eb57d0f16706799d2d218659a165ed2527210b21e33d3924a788fd09c9ca3f4dd03f4b0bc6c996b16919e5b824c5fcb33f464cd319e859c20cf18267cbf9611fabb89c9973565fcbaabe75a6e1a5374694859ca0cf16e2fcc3878ade31cb49ca3243c4b48c934459cc998736c394789d630e5bc759c2928c18b75d412a638216358b931c46a4ab58568730429bab683a88d0e63acb70584953743245f96712a929c28d89a9e60e13ccafa1a7f81fe3c4648f3494429751751e63a99a117216399b619a689c11ca069912bb8c1ade43c5dcb5abe7d9de0cd19f19eca9755ac654df9692b21c29291a6b465c70878a4a24a3f5850dd0b71fe3cc16e7e8f3215950751c2929855ad773dd3d)
)
)
)
)
(br 162
(br 173
(k 8 16 0x13908594230479b3a5f4c527a0c534cfd07e8c530cbe90b39415929628ce111b3ac28ce55dc6445885186b3c47298e336354384e39310d565cc716b31e1fa6a88761cdb16b0b319e638b590e25c67d770731de63c7b42d0f0c39e636cc7ade1593747786190b2d60e1674d7b2e16d27ab598361c18a708c193d3c5774941e26799f12538452d770c194b385871b67983067594b1763cc778e15dc4381c23595263a367f8b58799251aa788b599b2f2c996f03fc87ad63cc6db7e1faa0860cf3355870fd3924f461d6d71c6445ad836dc60c970bf9b63bc7fb2e9f87f8ef0be93116a2ccc30baafa5b4254b517d2da7098a0e12cd3d3cc0bf14661b8615c6399306654b10a7096d18e3c4314d319e798db0549933ac5dce113d3c4ff4943cc24a5fceb60c18eb4a7a5d45ecef3f43c431c12e5f8c7674f31b62f67e8dd35547)
(br 165
(k 9 22 0x24a728cf5dc1c23bd7743c384a1a5e10f5dcd50c79aa7b8254699c115a15a4bce510f355776e432622cd51ca1d6dca8e1fe4bc7987b977355410928e56fca3b8a0c7a5e31e274759fe0f63ccef5dc4bc77b2e0d319e79a8e0ce98f5ec699433cc708a18e13dc6d90f3541473fc6d8fb4bc3fccb8ef3fa2cd43395ad046a4a0d11c2bb98f1ca7f8cf070aee7b90f0e151d3d0db02cd00aee7087bb2e5ed2f1971b63fd1b0ff1ee715433741b63dcd509539ae2833c4e91a34428e4bc7f8cf12a4698a4d44e49283225a467a4a51830df150c4bd392344c9ca21e36cd509d0e111a6a8ef3dd9d0448b330c7b8598f71fe708f31351ee3cccf038472aee18a7991b4bc898bd8f326a7f8618ff1e6778f775c6447f85288d35a5a4e10318ff384cf1aae687f806333ce143c46ca19febb87fa8e3dc6b0344cf1e619e7f8f728e708f1214ad0ff0c31b66147b86d89510f1f6689854bc3dcd5384bd81a27ba5e3fd433744bcf08f31fe2363cc7f8f738451d7b030cef1773dd970c94bc25ebbb661c151cc2af6eb83fca392f694d98f71475ec6b5f430c798186469d63542b42c9e6a38dd34d5906795a56418aa39591a633c50cf71b643cd50ac8db4bc7f8f711643cdd0c55f571092a8e65c7b8df9836bc6e8ff25e0bd9ad3dccb8cf1b635a3dcc19f697851dad0569161d4c527a7987ba860ef63cc1a4ab4ade0dd2fa3ed39070b1e3ecbea4a6cc8d8db06e99d30c18a708db3cc314a1a367f84949e8d30cea6a2eabd8b513a6a8db1692fa709e61b67fa8e0bba4a354e119e36c36d433dd67)
(br 172
(br 110
(k 8 18 0xfb036c85694398bb3dc6381f6d29a2b78e50c98fb1c45683ec7b95ab78688b72ec0bb9ee33cb3b3a3fc7d9a2254853843265f5671b530a5f4f71852ce7f9135ec10a39460ade2d4bd8cf22662a5e34c32ec9865cfb5ec638db00c74bcbbb3a5288d2fa70818636ce14ccc996b34d0f1d60979462b4a52fa23425e5286911a5b9ee9c8674b383c99e709131b616e1b622c6bc3444e8ad3859d1ac0e8b3ad292f2725fcd11f4b397b3dcd50708d11aa0bb354978dbaee5b8d28f8ad26d9ee30c3c40922dd2f11a5dcf72665ecff0394ff234619d634d43)
(br 158
(k 7 12 0x33c6d8b10ef344468678b79927087785f9392de34ce10d33446095a0758db694469924e8b588d0a18b7182614c93ac2864bcc916233c5b9a21951e64956f1854e4e119322643cd32d40c30c3294b78bd90b38467a5e5685f45a8f14bc991935ac71434ce1494614788ef2ee3ac698cf4e4e5)
(k 9 21 0x9c97e3dc759c233c2d2708d319e6285f8d30f116e6289914a728679471ee6a8788fb8384c9216ca99e1e634c878ef1e20f5911351e6bb83dc97038472a5e3fd6764c336c9b6e25e78b0a0599e63847b9aa0d2728f0b1e5d569085a5e50c42cc78b73848918212a11a708d10d119e614f70a538221e469850d30e14bca1ad20d32341c9e2728354708851921a4d131460843ce51e63fd356743846a8e51751753c4db8dcb3ac28c114725e384b88e524ab48648f70f724a50c8db6e4e5777f42ecba91b0e11aa394384b32e2c989c8f7192192192708a18678f31a66a93364593034d9339489674214508f10d3192ceb0a304384788f316650c92ad2f695a0b49c233c6998a2049a8678f73543cc7786b059969384678f71aa5d93910f3c41e22d4354c9344409355bc43cd32b5cd0d32663ee49418a3849a8eb3259d0e11b63ac4ba1edb834ce11f73cc2eeeb8d33bc1a62843546291a324e111225e21e324699471de3ccad6459d64c0ad4bc7b8c10d526a7992567449424a56a5e3cd912f233a2d47baeab787287b90f235390798ef1a65687986a8f324ab48eb5bc9cb9a3686483c59d16e5a4629ca33c7984d4d69e643c789aa1ca1ee6a8ef2341ee6a8a18f31e23bcad7347d07b9aa1aa728628d51d6322929921925a8344f726a36c928929de392728eb43c314354758c51c26486496a1a23550f7349d059d0f2de34ce11821de39a674d696f3846991a1772de64c9c985384608d12b436c7d0ce9924e878468869b82b79670e08da3447087312e3c460a8e1a29798a33a65c21ee0b0a5dc2dc9919d17732633c6991a314f0a4a19e9c9753957d)
)
)
(br 179
(br 105
(k 5 7 0xb793113d1fac99e6494394588d50b11aa394cf0d51cabb82b86e8db4e4cd8a930d0f)
(br 123
(k 6 12 0xb593924a2f26341aa504be9ba9c8b50fb16e929c2272798708f31b60f32d636cc9354176b89baa1851d9d2ea50d7b0649c2354c78b88a306ab0ab5851b1e5bc3ecb736c28d47059ade25c6d9393ccfd)
(k 9 22 0xb58c117b16e0a5272c29772d228c2f64e5b30850de5e56b2ec5b9c22d25ac5f43aeb7939254dd2ee618bc93d171374be9a218a30c688b716b384cf05eca918a679e21666b4628b72d21c930e5bc59887614bb96930ce54bc10e29c519c265c788e50788d51ca628978d524a18f2d64293931a5f4a31f67085acbbafa634354e11f614672a6a6784bce79c2394788234f11c23f49ebe261a1e16b1c250d9b0e195232ec98f11952865f56f4bc5c4f88c985d86b4bc3786ac42839976978a3326c885d8c12245acc78b12f25f5393f47243269796b0b4b26c79793f47293924a5f4e1066c5d56b3f5850fd64c67a6a1525ca1e6d9470ad1864f42fa28c689935ec63811a5696b1466198a1f62ec9296e4d425e2d4a51620f6264519862dd43394648146cb8b7494cf05b8a35e4bd9b308506459d5bcc995a1ca468b7af20b796ab4a7a6352f12511a4f4bead61f62cd4338449427a929c22dea19351826d830c5f4db19d085614c69c22fad98be830d9517d66cf1ade3c4c9af6978654b888d4fc6756f2f6a19ba7f83848795228c5f8599760852d25f4dd08793a1aa1aa6e9763040a43e8b314e6488793113a6dcbf18e1935c4c196b4fc3046e8d527e31c724bf1a4fd16e50c1c250cdd3fcdb0db939176708c70ff10892f2f67f9ad24c28d4326631cb73ed1b043cc52f636d2f1aa3c51304fcc928e7e85bd950cc93564c5fb3a6346749f98d0294ad3246290a2d49cb0a5045dd7d01fa97b5a18f4bca38fb6756f19d10a3f5930c7b5a9e8615a4e11e21475ec35a6e464af6978e10971ad0cea8ebd94326ab78b92b4324324468e15049d1471c135a63c5eca3935324a0ade2de51d93029c3b99d3245bd414bc972727e98d3542f636d7d1356349e8ad33cf3)
)
)
(k 7 18 0x1de070b266e8b78bd9ba5f8c30b79ba7b8f116f1e27287899e1822dc528e536c89a5e1c21d634c7098a79807056f1e25689267458af62d47086745f91a3c45d4116d6ade369995b4f31ca3745b45b9b60b71ba2345cb4a5ec7086d9131e6b78f13dcd50f305bd9d1aa395ad3264bcbaaf612a3ace10f325c398c98baaf6224ef0b71de36c3046e8db25c71c36dad1d63cd6f3dcfd)
)
)
)
)
(br 154
(k 9 19 0x19d16a3bce68618cf3ac70a4a5d42de5dceb434b58698ad1fa1ca33c528c121e0eb43c628ef0fa22e3bc8d0f13556d0f310f3bc9d043c6199e3ec779c235419ec89ca56843c628ef0d11de3e86991a3556d0779c2354ad7343ac8ba1aaca721fe4dc9285b898afeaf96b2ce1de1fe79ab29e836d332f60e51b699abe42c7982be5b8c738457ce51b61d61792ea589ca18e708db5bcb39fe0db9ab0b718636c69a6675abe45cc386996b5dc1a6324eb16eb79dea1807eb02a19d6af83bcfd0758ff5d43fd3d50c928ca93130233c17964cc90d534cf32263fd675bc10d3ac98a865fc92ada2beb595b51c5dc0e5366678ba9a232470a1e36d671de2f25d47f9971891a6b385a8c515a67830cad9c234d171de7997f0728e11f636c798c9878d7d43d7721ab3a7205d4a721a0c13264c57951d673cc45cdb11733c0ab16a79a2e2fc69a262269b8468db43cd502fa6158117d67d673ccbfade0a31d664c678ef1fe67cc4822486b3a625672fe79ae23263fcba9313025dcb8a860d31173bc4c90f4e4648c10c919e928d51432ea1024e472a1e3669b9130cb9867d81ad39577306618c93bc7f8d51ad1a633c6a9e65682b4529de132758db0b11c236d390c915636d250ad9863ac6d9e63549d03cce12728b8eb070aee45d0f1aa4dd0d5654b)
(br 126
(br 163
(k 9 20 0x2ea1ca3046ea7a12a34a6e8c13fa3423ac0f72548b8e794333a1f4649b69186d9d6d6aea0ef324698e149406a9435d523182798f70e13ac6ea1a0e11b64dc5f9d63bce55845f5310e598f7241d617e6da4634a6e8c79a5685ad0752a56d09e9a63049185389ea6e2fceb0a7352a18e99af3bd5f0dd18e50c1832ceb79aa0b3a462956f384f316f3fa6b57b06a99a1724c4529e628c1ba668d51926d9ee1b60e536c79b5a41661d833ac5ec3cc778eb5dcc083741ba9894acc8758db435a502046d96f38466967295f508b8eb1866e8b96b4192294588b7186304eb19a45c1d62c8a51ee6e8e12d43ac1123858136c779ca1ba34c728698eb1ee3cc708cd6ccdab8a9e85bcd2b5a0c93ac204e11432626996a16f1b70da654c934ad684bc5f8a73345bb321722fc3745f8b93dc6da1a6a8758c71ba334698ef25e62ada1ee30c698db0f326e1ad36e6a8d29b67b8d325c1f11445c90d5ec2c4348c91727b87b93136c5ecd30ca96d35abd8f73bccd0584bc92a684d29b91af1de3dc418eb39663dcd33a25e868979d340ad6b2a161097b3263dcd21acab8ec9aeab4817d434af96d36c5f9ba3042fceb1613263acef18b16e50ce78ef35e192355ad0be92564cbbae27b829c354dd17e6d8c31a6b3a6619527ab49792c20cd1922fd9559c312b49611692c222c63ada6a87085fcb09923856d0c93069285fcce99238454a7a7585f8192494a11aa4c56d27a799b60cd1b6b693d3bd3f)
(k 9 21 0xdb3946984bd1726e3ac77ade2ee5b4929c53129c81927590f0eb3bc2dc6ac5f8fb14e929b6b683ac6dadab88d50bb923126708c71912be2dceb21e3bc0ebaee624c72de2ee5b9c23bcf307087098e39460b1266cdb0628bf3ccd558416ef09a13126d49e87d8dd21e3ad0d0d53956906252536c6a8708c293d2366d92357c5b8f359d3f0758758ef31445cd55b44dc98aea0b75dc64c5997745c64cc496d1b14f40b763d0d35e7b866aea2ea628c39aa1ba72ade1a646cbbabe1b65dcef0caa1a3142fceb0c71e67d8ef0d536d3f1751de3dcc693d4dd611710f71de4fd612eab581ee4fd0d5bc7793736a4f445c9e9ca5d5690d318632451a0b0baade4cd93051a1a384da97d1aa1aaba9ee2de4e4f30a52465d4fb1b31ee31d3727e2eaafacea0835a7d9613366d8bb9d6354334b79e618f3544096b15624c64834c8d9922ea609b61772da4f4ba9a6af86e8c92be06da666e9691926997b30c2d24e46999336c46d5f31c8585a4d32f65d4f345c3047593f0c3192bb84cc9c98616f494ba8d31d6648db57c4fc60ad62ee395693bc282648b5169374b583249ea82354ba92359c21aa08c19fb754b597161c3cc919335dc246df88697560d6f3dc2624fc6eade97a860570db4f427a61c6999f32e6d87b31c9189743c13d1a663a1e5bc8dabe21627277aee35e0c7b266da1e5ecb791b1861c2798ef45c43c798b490f0ba8cbada31cc0995272878f7ade6d860cc912e79a7a5dd2f02be63a1e6d8c31e698843d872ee998734929611a61660f62cc4e4d33853d42c778dd1d69b84cd9526e05bcbda5e4dc75b2a86ad222eb88ef0e121636cbb81b4b89aa7548581aac9a660c9a1a6aade6da2e18a77ada13712f2d4628645953956f0728ef45c9b8eb2ee99afaa083bcf30a330e65c4982fd9b3122c4a081e9852726a85f9b67995f0d546c1526949c9e657ceb1de638644db30e3747291b1de4b9374fd5b)
)
(br 134
(br 165
(k 8 22 0x971ba6297b30c0589462ac5c98a2b65486289b1526e84dd7b3245f4cd1a230e7d8bb4bcff1aa1fe65cf70a390f314bd8ff3ac2d20bd8da2947734a45c45c45d6f17224c5199223428e4fd6f2fcc5354f31b60ce961754d2afa2ce5fcb785a4598a52b59d6145048507dcbfb3a7142ed37564b785f9375a52f1aa0f36846d8fb35a5f48781e643d2f1d6bb8bea8e4dd59494e10b09ca3cc7098127e3ac7b822e62d972feb488b92f63c3ec3446a9ee3fd591d6ba8708f32ea36cc386a9ee4fc9c96f2ce92a8602eab48913cca193325c3cc6aaee384598dd45cd3)
(br 172
(k 8 17 0xd31ee1fe6cc3847fb2a3dc1773ac87b2e3dd251a6b48698f73541a657c629171fe728eb5d408d2ee25c6ea2e6995f1b619e36c2da614dd43cfb021e67db332ebb99b4dcc184dcb72fe5b55f1b6758f30dd1850dd354ba96f5b4f74e425e6696116a0ca7d4e506d8fb2fa728eb1ee3cd390e109d15a214a516a16e214e55a53d0918bf22e3fcc70f33ac374919e717f2c2374eb5b45b492abe0eb4946a92f5ec16e3ad5f5d42dab78f70798ad1cab786eaf69789b8e532ac98bd96d1aabf8bd8b69ee3ad755a5470dd1ee3ecaf85d4c09933fc6d8f30f30ad3547d8dd3dc1ba4e8b33ac3ac798cd1aa36c5d917214394d35a543)
(br 175
(k 7 18 0x9992f50ca08b0816e355315d5432f643cad93727e5f41f673445d6f4bca187da7e9e8c6917266615412727289f816ed2a867f97128213f3fd6d09f932604e52fa6146a9ba0999251aab6a865ec9b8c28d550450d3d0b715a3ed3f21e70816eb797f17ea390f2824fc1829e95b27e36d390b69fe4f4262264608a12467faea27a9f93950ceb)
(br 173
(k 7 15 0xcf9c72d25bc619374bc6782de4fc639fe45c87a5e4e4e51aa25e26e33c639fe30c919171aa7083554128e43c9993936c26e6ccbb8c31b69c89ba4a758ca9a53261622e53f27a5d430a36d3d5bc172668c2af63ac7545a59533a6153f197191654be93d1892dac299f5bd4105dc933546da722de33ca3a467984f50f2ee3ccd3)
(br 176
(k 9 23 0xc48c497b19518a3556d5bc65479879aee306b79750f710e0cd192675951ca1eed2ade5d459d8f0f71d6bb9fe35a59cc49770f760d1750c1f6324688d51ba36c8997624a624f734a195624d086a8b532a5a56d0b71ba1955a4f730e352b3a86b786d977192c08b69a52d25f492af62d2395754bc77c0dd2da38543176668559ee35e504eb1a63ec5faee36c7146aafe1411b6a1ade2eeb381b6b79872dc39459cbb99f3dc64cbb9fea1a2e998698a51663046e8cf0ca97750c5f9a53dc5b4bb8f74bd390f725e5043fad699d07575432452b4ab49752729e90f07b8c19d63ead2baa1ab31ed28b3a0b3ae625931933ee2fcd798f61c25ceb65414ad2a7a0eb2465a87598a5a431637491987187324c7a860b56b56d1ad62405fbea4ab5a63cc3872cdd16a97b4aca8708c92d29e84b96d1892da30675a463fc7ba4ab784284d8d11b66486a8eb48d751952da0e39af306ca97550c929fe44c5dc3345b8a09922d46a97550c16e695695b4c49ee0f72dc608bf24a75a66a38b392f0cd28c4d8504c516619a648334518c11dcd796737428c65492ace4f46099e08e59cd108524a26c599767f8d50d5067b1263ca307fa5e234dd0b319ea08bb3945f82ed2f18228c48c2b4bba5e6dc9e96728630e519c205687b1465f8c52ce978978a32867f9ca7d82fcc4b2a17eb68cd85a57748c558c9095504cd04a8bf312ca82252514ad296d2a432275cd69470b52822fc66ada59d6f0b38c51c25f8a3624d516d12326c6299e7989e851c798a3384bf3ad3f)
(k 8 16 0xba941089aea3cca09795bc9f8304799131d6628ceb4a1a226c5f8da89792e11a48c5f99d5bc669e62466784d8b736c5bcdd0cd384d507f8f72de3cd9d0e116e25cb7913018495384f362419d5bcf69933fc2dece98912f64cf31ee568694b79ee17e1c2315930cd674f33126a82cc354648a336cf7186384918308cd15a7f859cc192f5bc19a59d6f0c91eed29aa18970cdb3cc36c7b8709e628ceb50d950db0a53841b6a193717e72a7a0d293631c50c25cb73dcd50f72462fcdb0d51b62dca19ca18a50ceb5d569)
)
)
)
)
)
(br 146
(br 163
(k 8 17 0x34a34c7f8ef3341cf384f31fe34a6b4eb1a6137106758bf1a67781ee669aa394778eb1d95f57b56462c384384eb2f63fc7b8ef5653d1a102344eb561a2df9d69183dd230d69d631da15856d05f57b1a6ac8c08e1585670ef19e48d5f0798e99e26756d0ea9c236d6113d2de72428c62b5a56cc49d62f2314ef0759ad2ce1aa6dac29186d8b757d3f0f10c71e2799231ee0c319a609de07d5b49e9d6ba8af8be96d2be564639c21822fc9f9de0c31c2649b634c192384c18bf2343e8b899d274192ac8db17eb69d63121deac9ee998708d50e105697d385592ea798549a60a5384548c49ee6d8d297f0bd85298b2fa6fc619c246ab21f44e9d62fa5e46283246d98275428452aee1ca314708db07298636c9d3ad593bc17e30c60b026ccc596f0f617b3225bcc4881384698cf3cc1e6284bf2ce6d8c497f2ee7b8ef4f54b)
(br 165
(k 8 17 0x3541463ad0f1f62b2cb9d72de0568a1564e118a4fc7d9695dc1393145f466961384d9a1eb381775f46699d28ce59c2312788c78932fe1ece59d66cd370569c23ac6a9b33dccf075be22944e5d70a5322b482feac8ef312bb8bb87c5595fcc4b2e5850f0bfab2678b4ade03164689d3ad5927a5a473cef5dcd9a6e1cf43d6730c564344215592d2354a19ee61c31eb49872c229d3f0a933e6cc7bace6d85dc67a7a2ee33d692c21392b21d6b09c23c46d8b91aa33cf718f312584ac987014ab4942324bc8e12726697d27abb9de79834ad697d3dcc393f0b305dc83342614e119e79822c6899e3550f1a13ecbe8358ce9a51625f4cb9f67287b9b6ac8708e52c236d5b0a18cf3dc648c307b977674628cf3cc7286754336c7d8ad5a52f)
(br 161
(k 6 13 0x36cc95a463c70870992bb88d97b59c9787d823569272bb9de3dc3dc1fece86aada6b57706688d1aa7b9ad59d231a60999b67d82eeb69593847d8c31ca36cff0c70fb36e36c5ba7e27a6049caee7789fa5e34d5f)
(br 159
(k 8 20 0xcebaa39433cb58b719d31c5f8d507f8c93345f9de17e5ac679f61f607b6b4cd1aa6d87da5eb683ec6d9c23c477a7a0cf1f6c88b70eb4f410f27a708fb17e3ac79b1e18e18a62cef19e176728fb57dad19515f05b99334a43ce11a53cc62c518f33bccd6b43443ac7997e3aa3447799ab6834a708709ca7d8708eb366c595f4f5771cd34a3cc17735e5f9c21f6638c59a29e83850f1763ac7782fce13ed91624192db87d9231c22958936c33cbd82dccf18e7082ecff324af8bf0e3a1e6d861c519c22da6d8cf3ec18f324b78c7384679e697831418ed6a46798e51b66aac21de0e5624469771de9e877b1a1a2b6ad227a2f618a33e1f6af9893843ece51b6d6862bda0fb1fe36c6aabe6258d0c8b12caac2b38cb93705d8b33946785acbb25e31ce13fc32eaf9890c75b443ce136c13d31ce146c18e6a93d0a336c4bce13cc61c1e636d8718e4dd893ad5b)
(k 9 21 0xb58eb031c5499a6786689d36c5b5832ea1b675a1e0cd694224ef1ee3ac70c19a7098e34c778f70d2a4675ade05598e858858b734c42c0513350f2de63c69b3a3e231d773bc7f8918c118a394eb15a3dd690e11825d4af81673445fa1e708f32d44dcc50eb1de264e50254e116e758bea1e34c778e51ee3548d0ef1aa3e83453721e3dc798d52742be34d0f1ca1c2778f72b426e3dce11b63cc7787988108794acc8878cc9de3dc7291a1de204790ef6459d0c55d4cd0c99232ee3ec33a508eb56d0f0fb5fc3dcdbade3aa3bd5f5b5390b39c21b6614ef1ca3acbb859cdb1aa5acbb8bf1567b85ac334e11a62dd0b1ad2fa224598568cd1771665d8b7384ff19116b3263945bcc334234c70b3a6145697d35a7781c23248d3fc4e83d986758f74dd330215a50ceb8631ccfade8585b8c55a4384ff0d13427ba5eac87b97f02d269b16675a51c23fc778f70618b71debb9d69b87d9971a539479a5e5ec6bcc98c9b1e60c9b8f70c319e3dc79a5eb781f65bade34c87a360ce9ca30e75a1e0cf2163950f5dc6256f0599ca3fc878f11d69b82a4c08f143c4dd7b0e126eb7a5e063a1e858d32f6384b7b5ead84dcd991b38469897af6b383bc7ba723acbd864cd79fe3ccc192f5bc3fc16a4c8e11d636c79966adac2034ad0b6656cb6aea878728e15ec1f63bcb725e56d6f57d3d)
)
)
)
)
(br 158
(br 114
(k 9 21 0x1f66eb5e64ca0859cc31de0fb6ccc5a82b490b0b098928e56c56cb095257c3164c4dd45c6784c55f44d6f21607fad2a396761c0e1564fb2be31c8b8aca16bda5e0cf0ce96e764bd86195aac9614bd0f1372ce16e6ccbd95b28e384af82b45d8ff1b6b09f697a7e0c36ccc197d2be604858306ce93156cb386d86190b1b63ed0f57ca3a5eba842cb098e0bf384af8b71de9f8d32eab594b07f92f4c463c7d8ef1d6b08d698960451ccf93159c0db45c978fb1de3fc8596e22e4bc7f8778ff1d6a38b328c2944e8979ad14a7d8ff166568b79171a63ed670ad1a6acad20689f63745b8db25eb0a7e1773127f8bb1b61a27d8eb0eb4fc61ca08d2aee63cef52d430dd1d64fca5830c858db1165ad610758c382c69ab256da50eb16e36c8baea26e0fb31c758d331eac8ef27e56d8503bc678eb22d5931256ca58678cd02d30c5b8898fb4bc85ac2e286d8c09d52ea1e218675485ac2624acb8a4c8ad11416e25c55a163742b2374afa5e7d85bd5936c4fcad95f3aca510b1de32616e758d36943ec679771d6af8585171d63bd4b5f539)
(br 102
(k 8 18 0x798e11de2a5610374b71e6b087787b9691e69790b21430c79982e283cc6d90b18660bea0f3384778304f7216192798ef564214b082b4f71fe214dd50c1de3856951c3cc77a961a22143442c9ba192798ef1c2d294a14310b3847b8ef1e6b08384ad1e62855b2820f32cc4b8dd5643027f8f71de4e47994a1392f63dc1e2bdade375592820d156d6d0dd12a204518ef584856545a4c096d2fa2d25f54b075559764b698127eca83cc788dd5649f8698f30ac99e789436553909cb327b4ea9810f12868946e8a55a4b690a0e11ba4a8654e11a668ac22de286b49b10e10709fe68881585a52d42d233cd295b13708d90a2d4be99e788ff03cc6990f694ea9123aac88b71914e4fc9b65b59906d94b664f708d90b18232ab68c33c4d1152332504a394b2d26741a65056129657d433bd75)
(br 90
(k 8 15 0x19535a1e646c5196d0f709e46c56d6d2cc8d0adaf62cc7f90f42c4e4538c157c2845c8b70798c330e3054305b91b0f62c9851e63049b0f31465d4b9324eb0c7156236304cf02c5433fcaf8cf3ac5b9a20b71173cc599923ecd312f16631c698a19d644c8b81fc5bd432641d652d432be618af9612dc8d88d97e344ff13913957c15cb71a6678978b7236186a18c4b2a1692721658932a58433c850fb6d4d109cb4a57d85294dd15b2b22363cc7d8a16940f36044fcc08fb695ad1a2b086e87b1022b26795b2b41592be7d91b4bca191716e31c16146c5ba2e6990b1cc754758f3030cdd34c11b59ccb96f3ed2f062d773ac85a6eac88ba8626e3ac8d8f356c3ac7dabe9c8cb8ff2ee0bf19234c24ad25f422e3ddad584f327216f0eb2fcbb8d36247544e97746cbf85f5674e58552ce1)
(k 9 18 0x9c993139644518851825aca181863a91b092518709590925b88d0db186714c110ab488d96b2b2117236b4b5ac08388e11323443dc608d31d42145d8c31142d236ec496b36c1d42de3a98e30cff0b73ad4311a0ff264468e118230cb358409925ead95f0d15a4ac8b58618eb44a2644eab262452d7d4e417c1dcfb16e62ca187f43a89a4e4d114316634495585a502dd3f3420d2689813d2b0b1a2b4312b483ad395643b2b498916e565b50db1d657c3ecb70fb6d4d113117b584b58694f6981272b096b6d4a92141435a4c49611524282dd692b22648d818ac22c2c689d03ad4334485695c529418f6cce10708d346c60ace5fc3dc8b84e56d1c25ed2f067dbf4bd9316916934a604e12da34d6b2feac82de7f9174bc3ad3916f0ff4bd1b0eb12f1823a8a50ff0eb1a63047517e1c252966e0ab607dade43d2f57d85031a639fe02dca190ad2981644398e11817a4ea9ad0a19893fc2fc759c24aa7e1d67a43123858d0f727475b5a27e0f4d11af1d642adeb0831c9f8853fc8997b21e3025bcbd81ccff19298a362ee2de97ac2ad84a82b442b269797f56595)
)
)
)
(k 0 0 0x0)
)
)
)
)
)
)
)
(br 199
(br 162
(br 165
(br 158
(k 7 17 0x2d45fa726c4294dd1a665c35a66dc132e1c1366794d4b7e66d5b19b64c988ef5f424a5f4e11de272674779a650d770bb97f33abeb225ec34c898798d332eb39435bc1171b63fce29c237c77a363943c59d0c919e6c46989d18279843dbf0f35dc67a4ab4822e37db334c3c5430928df34c77ad25bd75)
(br 110
(k 7 16 0x469ee678ff0ac9ee43c3dca39c26a9670384cf1ee34c6d8ff59c1563fc8b9c2315591910d56156f2f61c265cd297b1675bd7d4e419238438e36ce11a6b4a8e062cbe99334c599c2b498345c28d4f0e31febb830a354be9a68b90f14738c6f8ff59c59d7146c6ccc986a9171830db2cce10649d63fcc55a4a78598a35dc51cac94f0ff326bdae22b260d6f4bc36c8d8e311737c2fe23453b3a5ecc89713fc3546face5bd43)
(br 190
(k 8 17 0x19e05897e1d4e10e133c608da4bc37c8b89291b1be678d98ab3cc674c91250f34e412e2a5c10ef1463cc56d7b6746752f1594e5d509f27259cbd8d8a62ba8da6285ddc13ae2c46087f8734ceb5a389252720ab3cc9c8c10a30a3674382389e62f66c52f272ea8da2fe18297ae26291a0599be3bd1b19d4bc1c4f32724949d1672b62ea79879a5e33c2263fcdf1de22e6985288d13e34cf303488d37c6899e1e610f1a29c8f3754e1314ad06e4eb1a2284c5051c568e2798cf1d61d69c82b6518b333c33cf70a38b12fcf3494e10e138c1e69291734cb50ef1fe59c674b7865ccf1b63fd674e4644e6aea19e36c32e6cccf1b68794f1be15677a4a1b6979ca28e53c59cad9136c4d280df59cc519e26818a4689f56d9d3cc08b91a27d5b3cd931312eeba81e234d850d35dd674e535)
(br 206
(k 9 17 0x5a4649a213e1e632470939294785353143cc979171c243c494f71b66a83846aab21feb3843ce124a3bc62ad27281a4a51914522f66447b8599c24a8678f71c238cd13540df2946a97e1aa5a4d31e2728bc8892b206e5594e4a19c2304a110f1ee314778f206789f564384a329498985325352b427250ce107a34c7986f87b2b25dcc90f214a4d4799390799920b337c37cff1de3cca50e12f6d695a628878db0d321e2f643c69a821e46495a1a636c898f31ee22c87ab26a836c77ad20ef3847f8cf1a6569ca17e3cc3dcd5142928da1be4d4798eb24a1be45c7b90f354354e50a50c91e69a843d591463c4d50f112e728728788e31ee394d55a4ad1f43c45dcc986aab64a859ceea72354a18b3a4a728518272bb8e53a2eeab6644745cd66468459c35472b221b1322b3a725eca34d42946a94326ab786f8d306fa363cc4b8ef1b44a845c978f71824a88b9a532e38c698d68da17b22e5f92f21e4a94635a684ea9e26a86f8ef1fe1663552f1a6728698e323643c7b8649de92ad21aa494719330d31c6304648d550c38d970628d3384648d519e2863dc678e36dc4bc8bad26858b0ff23635471887a4aad81c22546aad2c98644e09c2e190388150c89afe60c644c987899139464d351eebc88b8cf1fe2ee33d251aa4bd6f5648d)
(k 8 15 0x1311c250462ace0e1192d885183cd915ec729170ab384878f71b66aad230a2ee43cc996930a6a8a398aac8608d10699e6384c505f9c232459ccf0599be3cc5dcef0f15c43bcd1314a50e139434cb4843c5a8d3384679ca2a48d0a91ca5d4b8b8a2625e445c879ca22e16a504e10e12b262b0a0b90c21c41d1851e2628695c41eebc86798a6442d4e134434c71a866a862c2ee92afe19e2f66fc9997f5dd9130a067b0afb8978f3495750599776456f5644cc6a8dc92550cd99351390a34d4495c132e3c4a0b0a6644946a935645671b1159097235912620c937c698d52b23bc384d89a26286f97525e704e55a5ad0e12ea5a41fe45cdf0a516a708d33141426299e1c272872959234344678504bf16a16a688e538422e39479b666983c4df10f38c7b8d365ca19aa3225fcdd867865cc53ae709b31de2e418a8d9a6b483dcb51421e26e5850f30d2608778f75a57505dcb4b22ac9855bdad734ad)
)
)
)
)
(br 172
(k 9 18 0x9b344468ad13d09eaf66444f93a1be4687995a59cc916f08997b324df11333c0da2389d13e33cf31d60325677546d30a254e131464c25e898b31c63cc7b84a9c2ce8ce8db1f437c644d99e60e112a799131c63dcbf2b4d5056a5e5fcba9251aa7284f4e31c23ac1d66490b2ea4b83acd68bf2269796b5bc3acf8b265a84f5932de5d4326928bb9e65d57d079ace18a23472833cc52ea3cd475f43944288d4f4df0315391e65d57d45c5f48b8f30b4992344ad1ca779a632a1661c25191317b2b52f1821be17f2deb596725e7b9aa19718a6ccbda5e3327f4ce9853229cafa50cdd03ac6da5e33d9716f32e5eca18d31c6bb85dcbd9976b4ff0a189f37cb7ace51c5e4f70daace1aa42c8d4d42e26286a86a9d52343549f1eece86997b37413e2d4ad1eec28cea7ab484d4d50d52f634c9c943374d698d06e9824e4a199d4f5a50dd06792f1ba7286e8d5254375712349ab222fe5d43cc629795bc37472ab62724bcbfacebe9e20f71c22dc69a725d44b8bb23664c64c1aa4d450b3a569a50a1634182509ba33a634354bb1e2bc86dc3bcbb1133c59d62d6b0cbb3a6944e96918b374c6b064bc30644d693866357f0284e30d50eb4e4d3216bb9171dead8679390d525e19e36d2508d8a35dc979ad0c99ba6cd9b35e5f53938425e709761a6cb8971e20e319eb58c299133a34d394d56712f0c59aa4bce117f2dc539974fd0f)
(br 167
(k 9 20 0x6297126259d2f2722e236d4314719e326c287991b24a42d5b1915dcb8867ace1671c536259cc9b368d97f1d537c336b3a7227c59d770d999336c64a5e2ee27c2792f2d4dd5f43543556d24a2b40d52fc778eb1b736cf304a9aa36c779c67e86a96b25e3947e8e32ec1ee66c4298717e7986a8ad0d52fc72a26216719be2263f47194224a35442ce325e4b8778db1be6bc2b651cdf19e45c75946c9812f2365f9935b4929aa254be8a50d512e2ec6798a394ab0758e35b42fc9712512ec996a062b4a8989711b4ccdb833c850d10e2284df28c4bc6bd932fe5ac6f8fd2242ee8da7e6e827c62ccf84f6c5a50d51126f9bb0569aa2241468b8df3f5930b386a9b6c9862b4a79832ef190b16e6f8ef49464c6ead669ad20989ee25e758ef0fd1aa36c62cc396737c374ad8eb4e4a360c3ac8b9671bec98478e516a3542d68d93962c3262fd9f3141c2b698533eb39a616d1fa6c59135a316bf87bad664cb39c61ee33c698db1be1695b56707d11b5ecc683dd9f32e51c56ace6e842c5b9be62a26a0833e614d541ab887788d10b19233c699391a26289c97f4d419e758e31a25a8b497f2b6494e55f45aca183ac43b52344c287989f19e2a4689826285f4c54945dc9f850d9118a27cc3a6a2fc644a19a2614d55b41a6798e504a9e62da7b8d335424a5b4df1a6354c92b44bc44cb68c51b634cd52861852e26a97b1ee8b8cf374f1)
(br 173
(br 190
(k 7 12 0x60c998478a375c51c879a65bc3bc6490b0db45d93059d0f1de6d9475fcfd0648ef156226674f11a6628ce8bf0c5326699fa22e5a8d597736e4cd7f3cc44cb38628b52c443c5a93e11351c7f9175041826753d2cebb8a346c21c2de6f90f59c59cf0b0e0f31d6dfa8e30e5bd0b1675dd25)
(br 188
(k 7 17 0xb68e11fa45ca38408799912c445c46c92858b2a6f8bb2de5fb7e27c1e644cdf0b3a365ec5d98736e5bc9f8b3a2e5f9aa0eb32245cb79fa314b699313ecd84b91742c4949f9473265a833e7e8e51aa6d90b16d1fa4e433a70ba2b39770e11aa8ba1e0cf336394b48db1fa3cd672de25c77977193336a39a61a62a41fe9c96b24a354e50bf0f21393959112a59cad0d55b4f1)
(k 9 19 0x354a38d16a43fc9c8df61417e59d870678ff314699ba3369e89c86e8a39aad48c984d4ff4e59b34a2d6d0ada788e498322665c4e49291b0d34f57704e478afe3bac9b826a44e59f0cdb264f5b90e11c63f48b8ff61d6708b8b593d5dda51b96acc98382804e28f208d3c53d4e445c684d49aa7eb3609eb4a6753908d18508766c85b3e3bda961d6d43c83443cc394716b2ee51cc397b674d50ea28e44dc53721fa5ec8db420e490a2659d2720ee684fd15a1d4629522042726e8ad1be09d43c6e93f22e6a845d6d1d585504234e0846a7a0229ba3153909e91a928b3a363f41849c86e4cdace314e13550f26acc8bb83c93d13a3f43f46f9bac38bf8dd236a0b2a0f11ba1ba3550f4e43728349aa72b3843d673ae6dccbafe0d5704cc83c50f1d60df3749a9fe3bd390ad3cc12e4e444c7e9526154146d6d6443fc3cc878ff61c67837c5f8bb0df38cff1a633d670df32618a2d4db9931e27989e881325470cf2661fa79a2e3621a69286748d3142d6ce8d30c521e929ca1b60df24adf9e645c45c930930df1d6519930ef322c29920db38d0f0df18a59cd33f4b10f31b633c87836c6f9fa2d4788dd45c2fc1b67999335edfa8e25c7b0c5034cbda4a3cd870d319eb3b7e51c6e93e0ab37c67836c6fc9551cb78324699beb38cf3cc2fd130db8f1326c3825cdb2d6f1a1e1be2d4bd87e86fa36c890f19e44c6da2e6a89f8ff0e145c9e838cf321e51c8b843d6722e51d933f444c87887ace3fc79afe32e45ccfad6cd8ce870ace0b39c22250f28e37c718ef22e7e82264289718337d471fe45d1b0778c19fac3ad6a0825c7796f1fec3825cb59aa394504878bf3f51742d69)
)
)
(br 181
(k 8 15 0x1170e1a6a65cf7326046ada4f4729be3fc7b8798f74d40d55b4709ee3365b5170bb32624c89a5e3ba314709fe6eb0e08d45c3368b9ba5dc798cf236698c69250374469aa3f4e31fe1ba6e47e9b624a38c19e719aa3f4d30bc9c24d46164c724dd8e99935dc978e892f61c1fae0b5e5d82ec679ee3fc688d31b61aa774336725c13426c4d786ab0e396eeb0a6ea7211a19e38d3532e78a1e070593385851b51ee7e9971330f73f5750f727261c684c9b0a30e64ce4ae2b68878ff1c634c7503144c8d527236881152b699923541)
(br 179
(br 135
(k 8 15 0xdd36c6a8e33849a86e8fd1a63fc494cf11b1fa7190a0e17248997718a2ee928c11c607b192494c98c136cfd0899b697952046c92966266c98893f4db0609fa7187199e4b87087089f18a3fd1b1751ee0d6b826da361aa5057f0a08d5166374db64c384a09125dcfd06f1123fc70a5e5d8678d117e65c2ec1466e9b60b68e25e46e94667824c678a31b65f4dd34ce10dd0b3354518d33f41c23f4db19e6cc5d87e9663ee78cf39cf44cf74e426a3744699e36c32667837468ada7f8db4e43266cccf1ee65c6da4a4bcf1)
(k 9 20 0x8b89c846a2e6781e69999f1ca8b8cf5dc37e36ccd82cdbf3366fa2e18322e9c96f1be7b81fa599433266a8c91432de44cdb12628d2f12f3fc3dc1be38c698db33acda3616e33c6991b1fe22e33c5bcdf1fecda721ee1fe37d1b266bf837c7fa721c67e93e0a34cc718d3236bb82367e9b62de65cd99fe97afa6e8344d525e25e7e8c51a630e0771bc9298716e384629e62ec8d8b68c398a89845cfd030651a2e2ccfd3dc0d51467e9e638d9f2360469666a8e53841e68d98a5f80bb5b47ea5ec399f0b718a8d9ba0d519f35a646115d4928f69e71c61b65da36699be1a626619e384629a6324f30df1c13fc16636cbf3cc5b5134bc382798f726634d255bc1fe224dd11b192708b50e093d1ba3f43cc891c26f81722c4893f4384bb9ba3543ccb545c929a6c9ad21b63746a9131c6045ada1469a9e6386898e30a71e638d431c325e3fc2fc519e62866d8598bf0c51b6898ff2ec71b0e26a0b31b62ec471c6224a1b0e5a59337c1aa0df2353506f12e679e62ec6d845ccd9be1aa6d94744c2263fdc365c3fd435bc2b4628a182cdbd1029c9691120794e44495a3261b6a19ba8b8e30dd1b65d4a3a26698374ce93923408d3cc5d9aa9a9ee7885b9871b63c422416e36c708891850e15f4dd34c1ba6991333c2ec5b58318b166b799f37d390d517e294374b49a60de204b30d317e2de708b3224384648bf1ca518354dd18a2cc65ca337cfd45c71833cd50cf17e2da644469aa9c8b52ea13928c5b8bb0e11925982ecd51c2719fa7b817637b0e2245189306e8c561d131832fcd5837993112b7a5e0dd18a4bc4496628c5f8e33fd41)
)
(k 8 19 0x8f3224f4c19af0f30648e13cc284529c636cbf19127a3cccf1debf8705ad3224f5b105ed1b1e6c88db2263f49eb3a2fe704c88e10c673c2d4ce8bf3223842fc709e6758db4bc4bc3957917f3143042366a8db2fc46ca12cc3743dcd538c0db16638cd50b3314bf1ad0df97e9799d61c5e49886d88b354ab3cc5d43ceba8dd27a3f4d2af6699be0e10c10b31e6709be5f8c9075a361b63852f0b337cdd18436c1566a8bf38c3f45b9e634c2fe46c3065b9c63ccd50688b75fcce859a5e6e836ce31923ccfd18a34da525c0bf28c374b312e3dc17e70c599d66f8d51b644d2f0810de6bc5ecb699107197d5ed9d2fc17b23cfd18a558ce92e1d625cb53cc3bc7581ca7e8c52fc086519926f8610449fa65c6292ebab6e1ba1a66a89e9e60dd3146da5e7886a8708d51b617d1166293d3ccbc9134bc16e699ab3067eade0f32263bc3bc78b5e1be28c718ab226cd86292ebf87e8e091334c5a8f15e593)
)
)
)
)
)
)
(br 154
(br 165
(br 158
(k 6 16 0x1b13267997d0518b333c698f32fa9299d3120d991a27cc49e65fc625a924aad845d8924a4dd7b1932b6bb86f8ff1c613e1ecc49e6ba8798df33e2ec699312b6b78718fb2ee6247fa860cf2b69285899b5d55f)
(br 190
(k 7 14 0xfb044ccf1f63fca30708d118ad8913266bfa7227275427cd31c6384204648f67981f69c8da234b88a31ca0cf1fe3ccc521a2725689d1c937ae1b0a1663625199f4c4df59c14722e78dc109d15ace91a27c6c461c918c13cc72b121e6624999972ee82d7f1371375dd2556c5fc48c6797549478c6f9cb4e55f)
(k 9 24 0x1c30384ff1ee3ac92a6638cd985698219e6a81d4508e31827f94f0ce90d34c7fa2ea183d6a19f767486b261bd38c59afebb9830869771e2da86ccf1b5a5fca1b220bf9431aac8a1a205bd34abd86786a9ab19e798c895b0f31d667d9d4e56f15f0a30bb9312b46ab22262dc8d0a4a2ceb7b621aa3cc6f9a10f31aa4955b2de57c1252463859f6c5ed15f394acb3a036672b22f08797440af8eb6ccbbc1a3bd916b53909d1775646bcd0a4a4e40f32b64e9ad0da6485dc9895a49472b223a22b6bb8d895b15b15a39428ba2685e12346cc48c6799f32292abe3223cd59675d504c45ab62754ccb222be754989af6e40b39aa4e8e5644dc83cca332432450a4a4522b55f674322ceab2ee8d085dd253424c4a7b626643ac60a721aa2c46083cc7093a1b4c92b213a3ccbf9396441b4b7b72cea1a04e4b51ca664ad3aa76d5f06297f2be3696f17f2be72b3a33aacb9a0bf93924a919af262af8648ad13a394b7b3ae286accf939754342f6a0d1257549ca1a0f30cf354649917559d061d9d234dc8653942b4868f3565b55e421a5fd771ad39a6744eaf2c28cf9b330e5bc1febb83f6f0b3eb38146ad856d9f6448d0ef2846fcd98a1735d52deceb121be38c24645cbba862fe704f30e11829c8869a10cf5dd256b46bc98b8a342b7873dad61427264cbb9372b44949ca1aac886b7ac08798f11921e24e8bd8f70f3286ea84f8f71db146c88c11e2d087b93722e43c9d35416a7194722657c6f8324df1fe564b38b38d31923159d1851aa2d42d44f9c6bf9e60df45d434340c16c4bd8325d51a2c8b3a234c2833a3c8dae68c896a56ae21593545c8798918c15e4c2848d675bcaf96a19433c5a94207b9aa79851c9f1ee6f8ef3242241aa50d7759d911db24a14a1e46a8354b5272344508c16b5597341472623dcf33b66a87b8ff21e718645311826f8718ff1f6af8eb0b32ee3ad5943575)
)
)
(k 8 20 0x1e63c48993703adc333e3043c47b9aa60c89a6e37c79ab248c48d5f1fa1252cc5f4f322657d4702da759ad2465897127aafa862ce3fc778df0e112a758bd9932ce1e633c859f622e1de45c678679aa2d44eada788bb99135e6956b0cf1aa3bc8babea78cf8c517736a6145ab1a0cf1be6a8c55b43266a8c52740cf37d671ee694fb0688e13ac698cf57d590ef1fe09d1fe6f8cf1deb695f05f9c23c4798cf48d5b4e43ec1d62de66cff24635434d1750d5f0598d33547890d1de3ad372fa22634ccda7a59c3dca19131e6226afa8eba8ad8182494c93bc898d522e2b63043ad433fd5f0c506296e29cc2abe61c5f8858f353cb38f73ed330f10ad5ac9290d0e107d8e15b43ed8d5ac614322679aa19e2ece11a6b3899abe9c89899b4f50f)
)
(br 146
(br 172
(k 9 24 0x6f9931e6b68d35a470ace2d234d6b0c9216af8ad8f75ec5ec16e649693cc3bcd32beb78284c58d317756c5986b43f9b62cc69ace878cb97f070a1e394c8ace314bd8c9ade7d82d4bd8973c6698a5182afa723261923cc6d8f75a487a5e0ad9b634c77a1e1ee36c7f90f3ecafa660b53866cccf18a2dc7d83eec996b0c987d1bd56cbf96b33472ad23450b16e7180c45bad24ccd50718b73663264998333468808e304528b75accd1ca18225ce34cc19a999927785f46699e6ccc182b65f9fe2dc858fb1de999c20ad16eb59672b62b670857d0b19e314649f6169266b595b38c779a619e4bc779ee0e11de0e119e9c9810cf18a325693164689d0b3435773ac2163245b95b34c5f870d0b33c22c7d8e11a6778978cf3ac7bade9b81aa67cc99e63ac7b9331a6b491b0eb4e4af842c699de33c3bcf707099e34c999d638d3753c5bcbd9752661d61623dc979c233c6aa6e0e31c256d1b57d470529c63bc648274eb21a46c10d70472aee2eebf96f15b33a2ac674ad9621ee3bd775f43c66747bd7d235a5385470c12b6745830e157c13abd8df0c91be1ee2f270ceb2cce14bc0e12be879c61c226c979ee314699aa19d2d2694d5099b3a2c4be84099f192146694d699a2b52f3842b6708eb53c29c2dece97d162a3843459a8e629be34c2fa14667c6489733471aee6146cd693bc14a668d53dcf30c909d5f42ea5fcb4bba66864b5a0c91ad335790a55f4e11aa266af8869a66d8758bc8ab2b60df8fee19667081f9c31aa2b4e332e1d62ee354878e1966709976cc7983acbea8e65cb793734c6b4d9abe67a961ca644bf96725e0ce9d69794f1bea58648b557d43)
(br 180
(k 9 20 0x6dccb9e66f8eb1893dc6cc334979230fd5acd9b0e5ec5b8ea8798d5b6648da516d33e4bcd2b2abb83cc5b9b618716e5dcf324662d910a767d4f3069f8d30fd1872f619e758f11de19e7b8e353d370ef1ca36c4dcf716d37a6bcc298b645330c9a5eb387182fe99a167791b19e37c46c6f8cf93310f236c1bc617e36cc89336253f57c0c192e799bb14638c74cc1b0e9f8c3a660ff3129f8eb25e9b96756c2dc7e8df1f6394798698970df0fe18936c729fa21e69ace25e25db721610f64cc190b61c3fc12e67d0b1fe718f14dd5b1de1f738c6f8d319f1b626e718b6b0662d0b067b3e62c25c5b8cf34c49b12afa7a1ee37c142bb9de3c433a6cc868cc90d65cdf1d6628779a60799beb38ef32e4dc3bd77033e46a6e3144b9d62f66fa5e648d986994f21e57d6726e0cbaeabe88d8fb1e69e8d9b3ac485383ccdf59c4db7e3dc1d6c98d99e6bb99e072ace5890d0f70f72c4be9de57c2fa3669e8b32ce688cf1a62e42e4699cac492f36c46c37d5f18a34c48c3944eb3a1e63dc7292e0250da4899112ac48ea89546c8d057c971ca4699a2b426c56837cd3435853554b)
(br 158
(k 8 19 0x30e2dc648db0718cf3846f8db1ca7d85dcff0c499e7d833dad395370c93cc3123fc7197712e65d0f1a61fe1fe9f96f4dd5b11b2fa5bc79ace2ce5d42d4d32de644c393727ea39431b11c31e6c586093f0e56241e63846d8a573593604c3829464cd0b7228678b02b39831ad14ac287d9b3033ce16c467d8959d7d2f60d3286b3aea07b97d604e1286bb8798f19a650cb09775bc37cd99d533e59cbb8c919f17d2c2a3851cbf624b797719e798bd9854fc9b826d892f687ab6a585b8ef16d38652cbd90b2ea43ce30b794b33cad9a60c3a7eb69af50d5f)
(br 156
(k 8 18 0x61cc696d48c6f86446d8d548c4dd930df1aa33c6d8b73cd610e11be34c1be64cb314634ccf0cf30a30abe9d51ee7982fa709ee34d2302d4469c23bcbd9a56b486837c7b99e36c79afab089b8f30c49be43d675d419e7b8a30be9c279aee2ce4cd6f1331a637c77abea586991b0cf1b630e59c7ba9642d612ee3263bcc18f74dc7896b1930668cf1aa59c629e630a699e2b6832e8d9a64cd5f53c1810bcb3ed0aea5b431a6f8b74fc91abe53d430529a1334588798d31be1be312d9ace5dc8d0f21023944e9e27143069bb2a6145a828d9f2f606d9674ccc18a319e34ce10db17e788eb43c10b43d872eed28c1abe1c96e4f18ff0384db28cb58ff61c3cd7748d6d0878ff6fc8587ea6e195335775855b)
(k 9 25 0x43cc1b0e32e19725c6d8bf14e2dce306a99a0d543cdb1f62fd33246af9770d097d5bcba860c7e99f1a679a464cc06a9b69f9cb2fc6f8cf1a63bc91abe30e694698f1abe48d5b51c1e23246a8c3a7e42d5f246a185dcadafa59ca18a1abe64cc68a395f16e3dd3324617e33c1ab38c75aee91a7ea7835ac0abe64c06ab5634cf319e1e6384759b11fa7ba46b785dc538bf1b6718d28db19e67d930708a702344b9c6bb88714e7f99a1bb146a399e192758b79470d297b5dc6a9c625c538bba1e0c88955dca39c2324eb2fc17ea398736d23010e708df3cc1b35dce148c6497e30e27c4b9b67d8678bf08da8e2dce357d3f05dcb31e67d9474bc3bc3663549199a0408e11523f4b31e15e4cd38c758bc8eb19243cbf1f69f97d4dc081384798d52d43665d481182614c90f2048cdb15633c708604f726e4fb4a78438448c956441a27096a0e12145a8d28e1204c96b435a798f74bc5281a6d692a394d53341371ee1146a9d538402a33c6a96a569e111b1de625916b46d07b8c50e51f637d5f312d68a91f44dcc48d89a9644f68c91d5312f0833e2d54733418a34c9b99a6789b9c2c08146d88b533ea39d50eab5ac097b0ef4dcc3b4a468468c91aa4e86fd871a52bea38314d997b3cc6d95b4bc879671ee1be38469b0a0c96b46152f5d50d086b4a5ec1b35d4709a521a192384b513464d8106d34a4346d8d2d68695472ce1b364c91b5a468b38c534a2745a8e53666a4f08c98e5152295816243ac688e51b66152f5f54b0718a719e4dc2fceb1b6918be98b21a34a5f4c4b0e19a5f4869ee18933cd7a6e246b3a961a652d1b53d61)
)
)
)
)
(br 134
(br 186
(k 9 20 0x698e30d5ad26f81e63dc1e46f9fa314d51021fa6d82cc368ad18a798d1028c5c8c54bc6a9e66f87e9b6648718679d661c8ba46b4879ade1d69b8448cf1c63ac6fabea383cc678eb0851923ac91ad25f444c2dceb1beafa8e34c87ac24e43243ec698e31d635e684ff57c91a861aa2c49786a8df57c45c6f9a61be3547585a9e6628b384f92f5846495218a34ca18758d32f650d61037cf31ca3acc51a6b48354df30243c286d9a2eaf8de0c91b32eeb49396b41b66087f93e5dc588699e64bddb1db1a11d6b0b8a12e3dc878989c61a63dc798e376cd50ec314688d332e1e62c46f1690b38b345c9b9a650c2c2798d30420f35a567326629aa0cb9be394c51a61e6b39615f435469b8b078d298b28e0df1921be6a98a22e69ad20c550c69ace5183046f897a8634cdb0d32ce5a4f32254b07f9170f31aa3fc7598a2ee69a965b41d645cdf0759a69cabe0f31b6648c587598aa58bdafa1beafa8e2be354978f74dc22e37ce68ff0d13ad4b0df57c6a99550d59)
(br 202
(k 8 16 0x30e4dd411a648c7983cd6d27a9f8b797f1c634c9b8eb27e3fc79a6619a4bc6f9131aa34c878db1e69c85bcc98a351c51c898fb4bc4bc64c598e351cdf15b25e9f828cad8708c51aa326bb9ad6745ecb69794bd473cd690df2de1be9797f09ba664bc6f8246e796d36d6f51c9eace0c9837ca360c919fa1be3dc45cd36cc48c7f8df22e4bcbbab663464c3798d11734cc187ea46b7a8231a3ec9ca7a19a2fc67cd69915b4d292f1c331648c4f5935bcbf95b0b72b6d9a7e27e3dc6f85b4c98c561c9f9231ac34a7b91327e48c9f1931a53267ac89ad25043cce78cf48d6f51d610798eb1fe48c1774bc519f648c5ba7e34c34cbba72b0a860be9bf30634cfb5bca19471ba25e9f84bcb09394fd0f12f1a660434cada729b8d68518f328e44d2f3261fe3dd375a559)
(br 194
(k 9 21 0x3cc6f97725e65d3927e17e60c3dcd286a8eb1ba6b5411131f61aa698f361d390db1aa3cd3353d6d27a09ca9eb6afa0eb4dd791332263cc9b8d3246b78a7ae218726e5189f89f93336e64cf30f71b67e85f9370b71d65b4f73ae44d7f02dd131973ccdf06a8c914637c6e98964c799ee97a9e5bc1be25c678db324c39371a69e86d815a649be3dc70a5e0df0a536d2f0cf1c2bfab60f256c18aad8e14bcc49aaa0ad21ba2fa0539971766fa5eb48c39691e69992353cb7937036cfd1e637c3a8d35a4bea7a15b11329e9797f5a4c396f266a0ace1fe5dc038462ad26f8f76ccc4ace19d5a4d2b0e5dcc6830e8b9a64bcc19235bd410f2b621aad296d31231ad687b9874bc3145a8e50cf22e4bc6a897374354d30b6b5aa0a72a781c63ad2330e3ccbf16e1773cc5b90f4bd3f58413d34ca78e35a47593f19d27a4cca79fa31a6b46dd832de4fcb3ac20eb29e4cd693024f57f57c3cc9f93721e25e3cce11a637216d43c9ba725f59305b53f27a8793763418a5dd392c2c095f1d932e3dc336bf92f4fc0df17e674e14bd3d0f71d634d375a5590f30c399716644cdf15615b14e9789f1661ecf30dd3ac588e5048c5f95a214989a53cc6e90f354c518322e2fc598b496117e1f63943a8db2cd2f0568b34bc3d8a706d2d24f4b097e17d2b465cb39ad5a4b098a7989180a46d15a798d48ab37cd538413e798b389cab25c4b48d08729691466a99b584c9a2e4dcd31131c61c64fcd506a9c660cdf57d4b)
(br 158
(k 9 23 0x3ab120751a62e58937c1462ace117e978fd5a4584c6a821613fc678fd2d41696241a54137c29454a5ebe85c85b8e10a38c136c648668bb384fd0bfa82304df0fd3722fed0b260e2214608d11b616e385474bc254718e10e10a09c633e6f8e1055a1087aee51ca597b7456105edd1342b09316342d26d8b48bb384678709a2c494a21e19e16e7d85b92e2ac4a8fd5a4e50609431fa1f652cf338c272678fb17e7296a1c21fa2d4c90e136e7d87197b61c6990f26e2eea18684688b55a55b10f4e434c6f83268b9871ee43cadb3651d6152c1b63946fad2afbba12f2c2304950cf1ee34c4c88d14b1a6798c92d5ad02d4648e56b443ca59af2943f4878b577430e43d3f2d2c4ac214a2d4468e119234c34d3756d8102ece11a216e608992be52816e799c63949796a2be33cbba72beb4a05a4679c65a91a5f43f49c84c9410388eab48e16b4ee8a09771324bc57d395f4e57545bc7992f27215b2dea08528f2324254708ca1c637c688c1214ea8ad8cf2de4fce5585c51671433065fc9ba7e51c362a18d352db5)
(br 182
(k 9 22 0x3cc10a384649be19e384eb51cac8679471fe1fe978d697d312b0a821be3ecc48fd1e63ac588a192f1e61e6c986097637c5b81e6508b75a46e95f246a38972343f4798ea9f825e3ad3f5847ea1e1473cc3cc7fa869981a65048795f3ac44c669be678f34e41bc9194338251c3ec6f8588bf3ac678f34fc3ac7f8f34cc0b11b46699e3cd3902044c99e5fc7e9431e634ceb0c11fa3cce30f702fc995844bd5b3fc2dccf374b57141f63ac8b8f314130e72cb5061d233cd3f266a780dd3157d3724fc4fd0f4e5596d42d2384691922345a45059d27402357d51d6928657d9d1f10d691ad08a95841926f8eb3f433c79a720a85f5393da3f5b50712c24e43aa6e8e32641bd38c9c98234c8d1925a8be8451c20cf2646496a14713ab0939234650ff19e3cc3f4798c16b46b4e11313aae286e86e99e1a26b4b49312044fc678c51a64696a42b4a0f31ba324718244df19a7b83fe79b9e66d7b51cc9844c7b87ba5e3359d372625410668972fc376b08f319e61d231ba9f81467198925e9fa1e27e51ca795f0f350d330ad9b615b2f64fd4137c0dd53cb3a827b8f34e40c1b8628c3dcf69e95fcce9615a4c3a8e2f664c699612dead90f16f28e4c4bfabe1472eebf95b3263cd330cf897b5a1ee2f63dd475fcb0ad261d4f28617f3262dca18a338c2fc53d2330e798df4fc43ca79432c2504afa72d28374f71e625c6949785592f2b6b08b095f674c4856d171ee4bd6f0b92dec6a8203cd2f53d692b6bd86f8e31ee5ed312b207188d1363cc7e9be334f71130b33cd6f07e8fb8cd3b6ce92f5a57b51ca183ccc4ad21475fd5f2b60f33127b95f53ca1a6612338c6f817f31224897266b4a8e798b74fde5034d415bca19472660ad8dd5053953c36cad93122638d5f27e27e5eca195b29e9181c65ed5b27e7e9611c23dd0f7141392826e93f246a79596d4d5)
(br 190
(k 9 20 0xa38df09996f1a54116952cce8a796f28e52d2f0cea5eac85a4ad92f52c5b9471695056106d1ca0a331457d475846087d8ff1a23342ace51ee36d2f046a8e384669e619a1c2264e50e51be3dccb9171b697856c9788d2b4cf96126279a9628e33456cfd4cc0a33ac44cdf19a678c49e60d991ab0818acf91aac8c49af57c2ee52cac91a569ca9c83fc6e8e531439470b121476c4c6ac21fe608a78cd3cc56451c688dd2825652f1ca11a39561132a59330266334b13fc6d8993953919419a6f8e10e22f66b56131214b2be51c9797b584c4899394998fd19117b18ab095918918aafa723a8368979d933a799891bf28e504c4ac21c2668c12660af8da678f34e47e8a09590b4af657d613124cc564a799731257d391392b65845b9fa7294a22e1392c2679d622e6e8c9059caf99e3127fa724bc7e9ca5abaa1fa13356d4107ea82b795f0679ad312afa722be3663026cd5b17b48ce595f52ca3ac2e2865c44c504adb261be1fa7bafe26262cbfb12a7933097a9e9b81e63827e9ee764998df5fc3cc99b5e2fecba8e25e2ee67d471cacead21d91be06498a978f36742d42d4c533a60ad2a585a4df1a62e43044c8a79473f4a50c91e652c979812d57114b28eb78c499d2e252d5f0ec87b97b4bd4f2ee57c0973fcaf92f61c3cc898df3261923fc6b1a68b8f752c3dcbb99f0e552cc3a8eb08cd8cd93e16ad6872a825dc978c4abe9cb4a2ce4bcc097b2f209999f2966d8ff37467a725dc0f32b52f2fe33e0cf22e3754f3224bd7b4e44e59d565b5)
(k 8 15 0x2824fcc0abe1fe48c979872822823cc754bd96f2be43cd514333e43ca09872f6d2a722de3546ccbf12f33ec384bd411aa57c8796e9fac21b32de9f8529612261ee64d2f33e34a5847e85b92f254e50584d98c125ed292ad6819a798cf294b51611717942dc794fd0df384698d20d325c5d86232634e051976e4d506cd6113f1e637d8935432e9796112f193376b0b1252baaa78366e3ac2704cb8d9b3a5fc9993716133a9fabeb4861d2f266584a193936ab385a45fd974fcaf9432de25e9b93913913f43c4e5376d559)
)
)
)
)
)
)
(br 158
(br 114
(k 8 18 0x13721e3346f8bf13144c0de4e45b9432c4d30ad9475a4ba8a1a961310a31a68b8fb37c9f90f16121e2dd2f28638228c9f9fac885187b07d9a62cc5d9fa50c3ec89a5e44828d1725e4fc89a726d89f8a30b0b12322719831466f89f9611465652f19116e2e5431431de4483f83bccd17e51a720b79392dc5f8ad344b53fc2d258427e52ca316650cfb0b71669b82dca19f6379a211e6687e8778fb27e3fca33662ee3fca39665f860cd997e45cb51a67085b8cd0ada7243cef1371e2334bb1c21e2334df0f10b743c7d9b60b15a412e408991625653716e12e57d1721e69a161c617b38c69a162ce2823c4a59c61671628b9a62cc45c53a266f836c85b260dd4dc7894b2cc26eac96108a2b62cd0b34c8995f4e4cf)
(br 126
(k 8 19 0xe11ba5bc8dab616650c1c2304798dd1b69f93911b605d50698f37547510b0e32e4798e16b430250c695930a956d6f1d51371e64aa7e1e62146d8699c29cb2a0d31c63347b9c23aa648f32d44e44fc7a56f0dd17e9c8214c096622ea1b4a5494ab083cc718dd5850682246eb5a2ee504a9064a1e5055b13f51c56d67654afada0db2b63bc718dd18217f6bc699d31e91b63859d09790b2626cc4ebd2ad856ccd5049507091a1bacc96a15b0cd204a57043046e8db192d684dca38b71c271867c479b3254d69a6af8c0ac2d2ad20294ef12e3dc674989b31a66f8e31b6b496f2dacc8ce8644d36ccb686da622d436cc1152af96104c55f43ca3baaba86e91b2ce5bc1923045994a33a6c4950e31a65aad25b43742def49d337a67467ce112ab4b8a10f26e23d9165423c34c71a1e37c5a4d6b0e1c69f96f57d85)
(br 110
(k 8 16 0x114e289791b2862dc6908d8e23041a4ea943584c09591d4db11b146264c088d17e7f81a22fd1b1c428d3915f2b2584b73840e2648718214e33ec598bda86688344549c531a388b72be5642dc68ac226495050c4fd7b1813d2c690f2a437c5b8e128e68ac213f2dc372689c227ea1ab231250cbd97752db52941173846986f5c959d1b1695fc609392ee1a64e56f0e32261c512a228c92fa294a905988a5f49b0bf1b638c519c21b669ab60d30d0ace4fd8d18367d391395fc6f89b9c35ac25e568c133eb4ab218931a5fcdf57d8502be9c8568b745cd30712fc2dc9b9c62de52cf73843dc50ce330a0599c28d8a527257cbf3fc2faac95b2be17d56cb4a362beb58b388d9b534561051a7257ca508b0f6504b733cb508d96b17b27e97ab610f5dc4a89b9af3163ec1a27da869f8899c30699c2344b51936356f58430a59c4ca5e5fca18c896f3d26056156595)
(k 9 18 0x1611dea582296907088d92f14b3cc3ccb72345edc5754051125c53456116126e3c41de798f1234c11610f14bc1e69782fc699a2b0879b32645c52141be38c77897902b490f0bf26e6898104f8f3216778f71c660443c5f9a22a4c11430ab34425c718db21561295a511b27226e2da87ab259ca0840ac260425ead887897a6eac84489c93f43d612824a8bd8ef1c627e4e50f161504a56543c48587532a1a116ebb898b3642ca092f26e27250c3ccb759cb7833a859be4e55f0f12be50cb39955b5990e35844dc878b48b12ee698bf0db1561d4f114342cd119f2f652c36c891a12865058d21654aea11a2361144f8b13444dc5b95f42c51c5848d334a184fcc097550c5f8cf3fc08d9392cc519fe5f86ccfb0b346c5b8a333c85943052d392d650d1704e4b58fe2dd1733c8595b34c50c5b9c67082d23445a4cd1469794b384f70858ad83d19a15b13c56d3907b162c2a967097e2e45b82965997e60814e4fce12fcfb05bcad89e334a595a648cf08595b224679a67984fca59473ccaf91b286156688c91752723042da2363cd5b2cc538c12344e479a1657ccf3c4b5)
)
)
)
(br 126
(br 186
(k 8 20 0x17b08d9c63ec778df4c4324eb0629d335e336ce9971a6356394cbb6e0c51ad332649e61995e46297160c729411c634cdf0314649be48c448d3674e6834cdf5e5930649411a67785f9aa1e6718779b60ceb3234d7b13e14a2fc8937c48c4a8b517e7b83e2798e32467347bafe59d71335690519ee34d331231a63cd6f06f1a63ac3acb51c60de9184c4b68c1131394db2255f51c0d31c639475ad21c6b396f51c8596b4dc0e328d0f3660d51be395170b31f67b8ef5bc16ab4abe0ca9b63ad231932ce798e50c51820c46ccc9b3a39569236a3810e918b70de28ceb1d530a394d506a9ca8b90b3029bac21ca3cc51cde9be1b63cc649de4bd43)
(br 194
(k 8 15 0x1aa61c5a9230c3b3e30ec88f74dc1d61aa7b862926c98cf91b0df2fc37cfb3cd2f5a43263cc6dada5f4c38b69ee5e49ba660f326634d7d0d98db34c1a66db263224dd830fb16a79ac219b374d29911722d41a4c51aab68c9ad625e37c21e3bd8771443d95183322b084bd3730e48c6daf2ada7216b3ec919370798db6dccb98716e0bfb6e7192e30e6fad210f5a45a58710b4dd5b0db1a51b333e694e33065bd6905fb125ad6d0d537d5f0d527202c84562412a5ab5a46ce10d22366484b8df35415225ce367c2ee719e65f809738d872365f90f0dd2dcdb5853f)
(br 198
(k 6 12 0x102664b8ad24ccaf93916116a204b8b4a3024cc10252a72da8b49caa78b889189fabe5a4da89990f2beb89aa6556d)
(br 202
(k 7 14 0x1b6998979235bd5b5041477355b26e19abc8ce97725e504e52e2b48b4ac24e430e4bd0f0e11933246286957b326b8864923205410894e4306a097d1a648d4702052f0f08649023557b2dece99951d692d62de5a4674a092f2fea3ace50c1474fdad30e39ab8836c3246a9bab888975433e694b7b5a2a53917728e505695856d)
(k 9 21 0x5a4da8d30c9304334718d328e29e162604c119a1e63acd31bab8b8a2462c4b390f2be0b10ef53c97b0e51c45ca794730615f1f66f8dd4fc87ae20eb1de37cc919a3cca9714c50c91c22246e851c598d33ac236a795f03aa37089bd38422c5989913e6e8b210f324718d320419258827e2cceb22e43c6f8ef1a6648918978ef27e585693cc37d0b1641624bc3ac778df754dc9921231d4b09e615f29e6fa161e6325b51b4c56b453c4e49fa4643c1be42c7757c35a1926747092f182f2a8e28ead8312a3bca4bcc9a9eb4843c9186fabe9f887a664e5d51171d748cbf90f0a38b5795690b7bca1c93ca6e93126459db51225a58914f09fac253d2306f96f1a63343352312f695472621923cc6fa7eb490f091a2e4fc8790b1c22166fabed68b20f6a720cd326b4a9ec38a09ee50c2144e8c116f674bc8a0b12a3825c1ba34cdf0df1ee34ccd51cb7837d474fd6921e27e5bc1c69f94f5a49cabed6846c6d92f09743c6f8f34fc27e5ec8bab653cafa662c250ca795f0df29ea0a72ea848d4f2c2da8da29e4fc8d86fabe2662be56d3f1ee87ae26a81174cc714d292f5bd5b5046d434c2665bcb55055b5b43740205ad7156d32e5fcd7979262a396a28e42cc50ce8c551ce52ceb480bf384648c551d6926636ab3a6e0a09cab4ac20b5161394d32461d637c718de2255f1410a0b821a65198a1c63ccb50812e22da71438c6e8b20e11c61e67b99a409712d41e634cdf1ba1e6758ef31436c6e8c5395690648cd216374b898a2fe528e54cd4f06e98a34a60cda836c6e9ca2d462a9eb08cf899a9e3cd0292359cb786f8ef22e42d5f4e57d)
)
)
)
)
(k 0 0 0x0)
)
)
)
)
)
)
(br 213
(br 192
(br 154
(k 9 17 0x5984e8ad1b6af8af9f6036871284328612b4e10618cf246568b53042eaaf98a2fe4cc37c7f8c12460f11fe758d30fd1d62dcdf5bc16e75a66af96750c1d62ee60c67d0b494bfade64d370af9771a692857ceb1c634ccda861de8583c5251135fca1ade21e2b2c28d30db3ac3855f2ee33c294568c516a33cc14e54f27a0df0b3226494d35f444c9ea6e18233cd087e8ce96d50ceb1361255d4d31752546d83f4eb4cd5f05bceb19eb68fd53d47143106394678e30bb97d2f2b38df99726e614bbab21395e4182fa8df2b2ce85e46fb3a4352538a5f55f06297d0fece9895c59f14308bb961fe67d47051d9d684bf9396fcbbace22e4dcbbab25182b57135a0b54f437c7d8f71b62d478ae218a4949c813a51b3ad09315f41a69c8f15dd6701b4ad191274e2af25d45a97d57db11171932ea50c36c709eeb394f17757d330ad1c24346d870a7207f8f75dcd99171b63153959c5e54f0cb91723c1c65686da1abfabe5c50f52c6bc988918708d313a2ce6294219e48c6d8c327a7897d49418e634bea4ac9891937048d252c49b8c198a7889bafa3049eb120ef051a8e6f8eb3141de3accea8e7293d5d4304af8c30c59d669848c608b92842464dd933254f02ea758b31826486fa2e42d374f4fd01ccbd98a7893d3cc51cbf9170cf26e9287092324acf86d93a16719ed093117d1462fe98b3e6f8be89892370ce552d5d)
(br 158
(k 9 20 0x718c9326bb90b025d0d36a654928955dcf316f36c19a31cb38c93cd2f07788d9392c2d29b91c2bb8bb97f32e4e45baf62fe30a1e6bb98b6748dad223611a19a3959d0d34956907291734c6d8ff25e87ace25e60c1fe9283bd0f1d69caee0ff216585773061395dccdafe37d3f4dc2f69c92f1bd584226978ef17726eb091b69418660c799f64dc69a4a09b9c2324929d6375955bd592da5d45849f9390e316d78c624b39bf6cc61d9b3fc3367f98630a3c46987f8d31e24fcc71bf59cf31bf3362de5ec5bdc1624aca2e1c266c7e9890fd1d6878f10758ff12e624cdb269ba5e1863bc518e31a63cd7756c1b55a4cd8b796761d831b330ec48ce8b39833ec3ecb39ba22e698bd9e2aca86189374928be9672b27883bcc191322e9b97d1e22fab39315bc36259cc19933c53f0dd026c59992758dd6b4f48ee9b717b6746445ab5a6d49505f9fa52856cbf8dd62466cc48dd50c2fe34cdf16e4dd9d0df2262dcad0c31be36c898f14bc1c27586fcbf172374df0bf1ba6d8699de7e8d68b9584e55a547059d953f46d5612fe6145d4c28e502352551cbbb0e59cf106eb120950ea588ad1ba7e96107f8c31e2468d3494c2ad224a61c858bbace60cfb0e53123260ca9c2758f735aa38cab66624cd82dcd345c3950b3f4334c29821892ea395472b26f8334c48751a6a39ad0d999a624ff0668e55dd0b495375743bc708ff26e45cbe9831ad58450d6704a9ad2c2625a5032e45c4e9a51c4e162460d430ff30650d613945dd2530ab48708c1a8626e45cd32d45f4bb95d14722e4e4bf8e7947312b08b3a86728294ef27e1e6a393749430ccb8ef1a63258567c60c2fa6b5473066252517d5d4c2b6227226eb096743d4b)
(br 126
(k 9 21 0x1ca694c29b60eb12e37c44aba0f71c236d612fa5c4988cf8384ba8b69e32fe43b3e654a12fa161654e0992aea460adb3a59c45c6f8891527286998aae8664b52fab69ba06f8eb1b6d69995b43ac6fac23b62ce48ce69ca1be59d752fe4955d57c36c7095b0be8c5192759a62fa5b4dd16d2ea8b8f346c1c332a3959d59cb095b07799f21c2c45c8a11ba6f8b08ea08f35a589832ce2e4e50ef1d619a34cf316e374c50ef02ced690a6859d36aca992ae84f8c71de1c53bc648da3125a8daabab6ad2a380bf37c6d8e551c7d9855a4ba90f2be978494c2ac21b666c8595f5b42da58477afa53c3425d4d7a364c4478ef16e45d5f51c30a8797756d33071993312ae8af9c516e5a52530a312b098301beae96124acf97525e758b485f9695742c275992334574dd1be7b82fcba9d677835a1627298918a698ef57434d7545d474dc5e461c6dada5dcc28af86150f48c1b6af9235b479ab65f5390b534a7040c92c4a38cd37c3ec528ba992778b68e52ea8b8708eb4bd5f19d1a10df51c64abeb38117314c91c242d6d24aa782ea649de59ca78f724619a2463cd753d23954758543)
(br 134
(k 9 21 0x19b2be2ee0b148cbb9835bcb4a4a1ca37d751892be32433c2c259cff5dcc195f0bb95d2ce57ce13ec61c4b8c70cf2dce315d14660c679d6928234c48b138c59cdd1926085855930618913e71abe6f85846492367c2c27099a2c4b38aeb122463258305dce148c65c64ad2ac95b3cd3f067593226b496f0674e29e664c87ab20e119e79ac257d3f1b69789795f4c42cebb95b0b71d6afa6605b8df13e71abe3cc57cbd8b5195774294d6b8217d5ec66c9f95f18675866cfb3ccc51372de35ada86d4b56344dcbbb0a6e8af99b1364dc36cd309f9f62be9b8d316a589caac8bb86d8b118230ce31ca37c6e8879a60519d6678df1ba9b8f356d3917d1925742ea2ea67d3938c6e8e50db27e92836cfb4bc1615f56924a5d4df57c22e3ccc197d36a4944d8fb22622e4dc7f96733e518cbb622be17d3cd9726eb49be1627298a0bf18a7985a51711757cdf26e69824aaface564494be95d65c5a4aeaee25e9b86159d36264caea2e70a961c530a9994b0b0b4a6d4c296d4e438c6789f8b730633ceb0af9c23947592336c7ba4a10e09cb0a395592e26789b8c960c2947292557cdf0b4a2670cc194b24a97a9e16f246c192f0c90b119a65c3ad7512559cff07910e3ec759be16d2ea6fa2e0c31927da5eaf8384e51b55a41fe32497ad2584bdb2a1be1be97a4a32a9c9755642be48c7291725e708c90eb4954f0618d31be3957552d43)
(br 110
(k 7 15 0x6db3a3943e8c551c59d3f30a1130ea3243fcc3714af80a8b70eac48a394b27eb089f8314cba8ec4b2a04c8b6624519fe45c28cc3394c29be1462dc8b9853045a4be9d10bf14f1ec61b8a1772b633ab3ad23ecbe93165452d8546d5d)
(br 146
(br 174
(k 8 15 0x1beaf8104eb5dc60cc98f338674ccf8624a32f656ccf9670ad9be5ec599a6be8c48e1070ab6639c31d134c67d7b1d6918384679661c2c98b11a648d370cf1a648d5f51c57c679231772be1c6918698e342d3753c33435ace9972c42fcbf8f62bef2879ace0e148c48dcd09194f61cf10fab1260daf0f1376af87fa6ecf87d9373ac2ee9193739ac6867c3cd673066248d1b30cfbc6af9bd0a7b3ec4983715694fc0e13cc91a8e3bca793706fabe60c619370af912778e697d3cca78708d31c661d2367c2ee59c7b9e657c918cb9c72ce6d8af8bb9de48cc35a54b)
(br 182
(k 6 17 0x30ee08e31beaf817e2ec7d9233847887f8b738c678669b62e26b4df57c6b4c2ac29f86790b0d699a6d92353c42c1fe2dd3f2d216e61d2357d432fa2ce56c56cc394f3c456c9f93316a34c6f8ef57c29e758f748d47)
(br 180
(k 7 20 0xcbae23948d0bb99a2749b8a58f8857d91246fab663142b21e4cd2f6e28919822b238d77312e08bb96715925e3dcb3a86b884e88913f12352c312af95950c8d3959d09505eccb9896755b4fca1b2a6145684fca1b2a1d42946d15a615bd0c1b8a5dc5c92f11a6242c48598925e5dd4f059c8d3860d63bc6f9892955f50c6256132ac681a62745f962728678d313a2d4718db0872ce5dc9b9caa58a5a665c57d)
(k 9 22 0x1ca0e89ca469a102547296afa891b22d68d6b8a69432250ce2a7ec6abe03c2cc8eb5dc8d38a394d0b3a6155b32a26e52cbd8bf8f75bc73c48c3cc2fafecf9bb34abb84dd6732222d93179246d08085385c11b40ef1beaf9776b4cc831c6d8ef57dc13344e46f83ad331be5bd371a610a7d98a0469c36b45bd9906d2dee099a16f3869199308d2c4e56446645bc0a2f496f2548d3822de314e56959d30a0708df162fa89518a3684692f052c775dc9bb8230610f23577664182af87b9c928e9184dcbf1e653d776b453db50d6aee5bc60b4a35a66595335cd0bb9421e443c162368e1644d28d2923684cab5a7a4224589cade833c7b45a9c23141c233c6d12a66807a4491a314dc852c8938406e34c4c87a0b4628e12d4e56b418a3047514a395bd2b4254694e516a1de3ac7298a4eab22661bea5818e234678e098a2d5473762de5dc58a6e3687b8bb9bd0b32d5376b41de9b9c128e569c20a59be2966d8da60851d9f38637c9784dc7795f43d4b2f6728bb836c6d1b51673323699d3842ee9b98a2ce5dce55645dc19e2fcbb9caacabe9cafa17710f57cb7a9656c1a61e45ab5a254728ad8adb9a6d4c59ad5f5590e4899564d68e5152ce8af8e516a35ad29393322945499aba8c69770c51821e446821e678c1564c18d2aee34a4bd3f0cf51c64c9fa9639a60cc898b57c1eec5a4666846848d5f306668b9182c6819ea59471826280d6624618da5a88914b0ea1a4ad3857d6b41771b43e92f1a6624f4afa27ec68b913a0e691aca9c518d37af499a2fa629523c2734c89930bb9df4e4a59475f41b40cf23489172d699a0d68e22fa4495a1446684e57d1d5bd12f634e50ac8790e12d4ad615610618f32be48d47043dcd16aaf92353d71)
)
)
)
(k 7 17 0x1692fa9b8fb0cf30e08930c708cf1a636d5b26e614a79310ef2ce1c22b5592be11a30c85ac222e3fa74cb097f1616b4c1a8e1c660d3f14753d895a44dca395f1832fab08a3aeaf38b49852b64c45a53715928ea7b3e1f62fc4695929ec686743fd7f51c989615ecdf)
)
)
)
)
)
)
(br 154
(br 174
(k 8 17 0x6a84e91726e918d314533e1beaf83dd4b48c3dc37c7f90b1c648c634f75fc7ea6e092a965149c98a3cc7e9f629629660c7b9232b26a82969b9aa608fb6948d09b8732722b6cf97b37c34cbb9de1171c63dd372be48cd50f30a59667d9c204e88d6f4d5152d28f20ac8a333e79a962dc9195f26e1de2b633cc99be59c5b89b94b315751821373ac4b92317b1476f4c54941bea593718e5144dcf73542ee136655a94dcaf9792e248ca29fa6486d9791be30448c9b842c564452626f8ef324ad0c94945dc919621862b29c8f31122467e9253843849192a10a4949c93a19e1e63ec679c214667c9b89b95f33c4dcc137cc528430c688c915f0eb0ef56d39045cb399e2ccdf0f31be60a961fe3bd4531452c9b8cf0730c35ecdf15b28a9c9ca09198e34d0b1ee0e19661cd172463dd4b1a10f33dd45354f1)
(k 9 22 0x7990b1d69199b1a6515390c6886a1ecd8288e51a63c591056862afa708db1ca18543cfd17d11a6085d99139264cba9aa3cc28c614d52b23ccc9036cb319e4e50f1e6698878f31fe11a3cc7b9aa08d4e4e53c54559c1a60db4e50f5f4c884e577322aca6633e0eb16634d2321660d252ea22e6f96731a9b93d07d9235fc3fcc38c906b186204b3182b396f50c4947e9771134dd470e692307930a7d45fc9b90f324ad5d44946487b93a434ba8ad07191a608694e31ca3c4698f7355770a1051b26304495775e4788366bc8baa6ecd99f19ec88508f161439678cd9b620c118a27227ccf1a6798928999c127d7f05d4cd9bf13ad8b66754df6841335fd391a6bbafab3989059cdb19e8791728e06d8d351c7f9331eeb39e604f90d6a46f4c28c167d6737c3664cd6750d711a135a5e4b897d30a3366b448d9f3425dc3229c8f3515595bd4b06f86f9c63bcc119e27233e6f8898c32723cccf31451c70a4a0f337c758c714b5bc36cef17d5dcd3014636d173cc1e68b879a8e2cecf9be33e5146f9dea599237e1ca24a314973fc32e7f99e12ebb8c70df3bc624ba87f0f3515173c41ca38c70a723cc8b8cf18e9189186a92552cbd8fd4dd5b0cf9a63c4ac8eb1aa1a67e8a38d34945649bb061d6918d78759e21de698cb9fe48d430d11ca304c38778df1a6bc891ada1a62da434eb56438c699872ce21c91ab69c874cccaee26ccf9311d609d39a644d28f121a9cab28787f92304c4df5f5b13221fe65cbb8b3b86bc959047b9e0d322ebc9873066f8aca864f437d7d2e2cf8479432fe51c679251fc22e23c6287773c70cc19235fd0f52c494a18c50c722e6987f9773ec39e2dcbfaee26d0f4cd5f)
)
(br 158
(br 114
(k 9 20 0x3664c59128e2eeac96728a62419a5f8af9612b28794b1a52fe37e5ecda983584a297564410f2f60f47e9d1694f4ac2f094a3a25845d59128ae6843cd11a61c218937c64c6f9fa588da4343e84b99b2ee50c9799a1a62962fc52d0f1a61fa409861664995a34216f1fe618d298e37c438db57c4bd451435642ce334c316644c7197e1892fca1a962be2be978fd296878585772be68485a6e52ad217b584ae8b09596341cc1445f9be1623849d0971be4287d0878972c4274e133443c6987d8d33844995a037ce357c57cb72b231c9b9f6085334898e32fc0bf2152f1fa25ca5a1e52ad207e9377a4709a15a5cd7145bcb08e131216e37c51c38d892b218624c8b8db3120df34c9ba8e7e87e9462be51cbb96e2be56470cd3116a196222e0b7624b784097e1de6990f30cad06188722e4dc6995a2c44e9c2b482fe644bb96243569735ad056ad20758c33fc85a722965bc5b96749416e2ee5a4ad30c85a5e4dc52cb395f25e42cdf1b624a639f61672b2bf82ea4e4c345c6d9be1c22b259d3928c2c457c778ff1464ea4a0df1d660d5f1fe9797e0cd33ebb95b2ce10b0d66252f24ab48b3a8a186a5a1e042cdf2c4b08cd1b4272618b72b4d35f409c9026195a2c46d8668272dd89d16637cc3216568b15f4f1)
(br 134
(k 7 19 0x13f3341ee3ccb099a285c515223416e469823124e43243886fabe3f5690c950c325410e9ad243d4b0a595f2de2dee9b6e16e31230d9b5ed6117d2be6255b0cd204f6860a6e0beb3e624409410599be3ad37296b48a39672864fc9cab2da94a1b656479850450aba584e106497d282b08a1ab252b2a05f4c95a437d4b384608b71373f4acb0a26eba8585c518234a45c6d86d9612822eeda99a36a689c52b2528aeb0a5d485)
(k 9 20 0x850b491a37a3acc8bea152ca9922d23247885a4c95f42c478b2a68812a2a55f28a50d0b1852165a4db0eb1b62b242d85152648369672862729b85145d8c95f54b2be634e11691462cc5d49c8db27e56cb3a1e0bf36c70a96085ab257d691c15f4a28d996719166575324d1294698799690979b642ca18878972dc49008a79ad25ec8116e428c10708c909543d611e20f32c22a470abaa08c198b21eacb2a08542cfa84a881152575955d4be8564565a53046d457cbb9bf5a4c894131a2ee60ca0aea5f45d53966457c17d4e4a5aeacc9412a425c8b8ff1ee36c384bf34417e689b50acad264426eacb6a50485272e094a38226e57dcd3222be34cd29915bc59cad897ade42c1913fde31de4bc34d0b061afe61cc58c8b3edfabe37e4bc8595968435e3ccef2165ec38c78abebbad22b260c548e116930c57d0b064abe3dc798e11c633e5a4afa961c6788d30c98e32b6bba6e46aba0b495b664d4aee0b494a68b42574c1aea2b2344c89e9655253343c40ef5a4b097d2fc8782b25f46d704c932a5281b53a25044b94acc9d50e4ae8a95d42baca84b94a2b2e090a568778a09473cc2eeb496e1026d9610166bdabaa09e921eca816e36d6957c2ba618f35dcc1995494034a824dc95655750694e31b65855f28250c2ea36d5f306cc9c12942169b98313f57cfa8afad26f4c8826e51cc1b4230e33e73d7b216a0961574b79bd322495951c52d2c28ca87d5d413a60cafb322a46d5611776146d94a12f1e6b381b326c52a8e758db30ab490f514c917b2ee62c2355d2c22baea83527d541575951391470da57d69312528b48c96143dc9b8cd2be92864c1155d09d14232452a8eb4a8a7086d8e32ea334b48574c91c6468a3989169614af8a92c252856cae9c636ca3a8a2ba5a40cd5a49b8a10e63dce31d636ca51371371ee718eb23495304fd)
)
)
(br 162
(br 172
(k 9 21 0xe12165d46d1920d11d61472fe1248ba965bc929c236939314705910cf12f0fb21e679c23242d20a528ea58c93bc858eb1673ece114b2de3accf1a63c4c52341772fe5bc649c23acd29691e24e48d1a16555d31a28608d754c906490b3845f8f30c93acc527432a52c3240a127dc12de4e57d35a369c20da234d30519de1f63bcc912e34cd10c92ba234f12b459c2ce52cf31c67090b10b34a66cc889b1b6648678e134c08d33c3452f32e7090b12e31c5b8db1ee8786982ee638e6644a1a162ce898f721e789aa125384778a315a4e46a89c94334c286b493931a57433eb391a7d8bc9c110b0ef52d6943c59c4e431451a5e2944c8d5234102618858ef29434cd52b4ae9e20b118a9289d132754ca975272be9ca28e44c62831469a9669443c46b3606294acd99159c36c7fab657434ccbade5f5391a52fa65489859d850da1d63edc11ca628654228d530c59c52d472dec99c29783fc26d6933ebf9170c31f63fd8350cdd)
(br 174
(k 9 19 0x7b8799d53fc5b9391a530e2ddd114b14b5e5831d11926a59b0cdace52c7b8c19de3069fb421a91bf39ed0a962ce3aa61da11cab4a8e2f644c2dc9f83ac69af61ccf31c25fcc52722b42ce684c9162384fd5041a6788ef1a23ac3061dc779e645ce10db09b2de4fc1ee51c9f90a6d8ef0c71de69992314504e13f4505390b38fb18ab4834c8d4e4a59ca16768459c7b9832fea5a4ad68324fd1ba24a729a53061830ff3748d1ca4954b1c134260c5dcd68e55a5470eb1ee254bb84a9393744e8758730d0af63844a939234c55060d0cf8cf59ca597f0649e60cf96f2167991b3a66499345c5baee1e25bcc399f0e11eea5b0608b2ce798b72361e63dc69874d771a6374c1b3e5187997f33c68444c67ccd8db2fc69ad219e366cfa82e087ba4aa381cc2fc9b1fa27cf30fd1832dce30788e685a7e6a8d087e91b1e62fe3f4cf9ba30e3ccc99a6b486b57f52c1aa3f57f0f72b6b68812f616d2f6a394b27ed08ad97b6ccd6a822de51c2f2bfa9667d837142ccad8eb19e34c778bd8d3354858b4a7e0c51febd862b6678867c7793f5a419359d6951ce89c91bb6a4c188b8709123bc102b39ee42c9fa827e8ad8bbace4fc7da364e595)
(br 173
(k 8 18 0x17b0ccafe1a6bab26695690ef3365d4c3a961021fa3857f33246c3546e939342c28408cf28e44d7b04fc629e64e585654c884d99b3667f4409d55b541052c898d319e6e8e151c7790f0ff59c59c77a2e3265fc3ac518d312e46d472de6cc18628cdb45cfd1d72de3bca08d30cf1c151c28cef0bf45cc53cc3fc87a4abe87e9411171fe272628e51e64954b10f1c63f4699aa29628c6cc0bf38467a9615a788c13ccc51ca1fe928fd5f4615951cf0e53a2354be92534aa5af25b4282528d532a61c6cd7903ccd9b82a0ada51d9f0f1142734b68fd0798fd75424a315d313ed8afa1fe9c83aaa59c95f5995d577)
(k 9 22 0x1135fcb68795008dd5fd7d12f2666ed773221b61aa5f8c916627e0be5f9e634a898c89a6b783cc664fd1bab682fd2f1e6c8b6e25e3325d4d68c95fc34cc3b22c98a08644975b43157d07e91b704519ba3229f887887b2234ca3869a821a66eb261aa3941aad0ada36c45c978f314a342d78ff5dc355411ba18a49469afa7883f4db16e182798d311725e0d1374ff2b43cc6d8dd1c68da72051cf32fd691f634c789831790e15a4d7afab78354c38729fac19752da51c342b6a821fa3157d0978b72a4689baf68649171fe0d98e31f6392c18d5374dbb42cd9871c73d646d0187198b5ec7b5b31c96c4374728e10e1294890c51ca25ebd9b128c9288944bdd5724db96f7042dc798c521e69afa1393746a8be9a6788fe9930d51e2f885bdc15f4cdad206d15a708f10e10c51c2568f13541f636c8b9134bc352754954e4dd505850234f10979252fa5bc6d384c50f32b422e698f70429c23dd0f1e26a82a50f046a724bc6a9e2728e88e88c917630c6d8a319144d2f0eeb3630aa088d32210e2fe59afa9c9ba678e482367f8d31e6e5845cfd6fc5a5b35f43fcd98d884e9bb10f5e5390f10de4cdc95f4b4aee1255f432ab4adea3b3e1f6036664d954bcfb19e36ca3ad25f48b9133945085687291a50cb69e2286698c90b485997d36cc90b797d45cd306d93f2fa7d9ca7e9412056702b4684d56156711762cc38e78a08d51ba708d9b2e34c186978d52363cc7f845d0f1c63fc7b8f30e31e63dcd5384494718e53bc69ad2bb81c2bfa3632e97822cc53cd470dd1aa3bd9108b9a614722e708ef0e11a67998a3669c8788f34bc366b39ca1e6314b38d34957d0e11a624a1ee6cc929c234c77b420f1ace4bc5a5973146cc929ca6957d5e4c1815a788e53146ccbe9a61bb192bb94128e779435d41aab483cc9299f5a57d1ad5dca19835bd4b)
)
)
)
(br 146
(br 163
(k 8 21 0x3843859f1de33c7b8e08919c352c668d31de18e70da55bcb395f0bba968d83ad372ce57d330c92f60d29d63fd935dc588d506cd7f34aac9a10d51591266b4eb0cfafe7baee0f71c1664d2afec184dc5fb42bda4634c2f64dda1306c38d08c319e34c91abe1de33cb38ac9ad1de6a4b3b860e12ce5dcf367d4b57436e684d6ade59c99b226543dcaf8d32963ea6f5a50fd10a0e1a96f098a50b1232e6cca589bb420918a5a1a294cc95d3146094219a64ab2694c8aea17752c29664d337043acafade2665bc46b4a12f664e5aea6457d0afade4cc5fc0c95fceb07eb5a6d8f748d5d5c43223fc708699deaf819a2fc58aba564d5062992304204d13ac57480c639d633ce1061dad1d66946aaba6d8cc9ad2ba5d4f748d6d)
(br 161
(k 6 15 0x5fcdf1d63bcc9316b49390f748c998d30728d125e31c718ef30c6a86f8e51c27d81a26f90d18e4bc7d8689de2166aad26485b89334c46c7d8e51c63553f1b70fb4fd2357c5a4c493f0d51c260cf730e59d4b)
(br 165
(k 8 19 0x2d21d74bcd6afa624236af8ef27ed9874d9f0e30e333e46ce143c19f43c679c631438c679f625e33cf35a4564be8ac97d21cc2833e7999ade9d30d899a648e10c925c3855f3bd7708d26643cb48ef3dcc382d2384adb26979834dc3cc678d313357d670368c51a6b4991030cef19e2a577077aeed084cc6194a64491abe192d6983334146628d32d286aea0a1384cb8ef2de2ee6cce28d68e53c4faabe694c183dd7726e2462357f56430eaf9836442744ccad9ca6b4b7b121cac281debb8cf1be48d5f15f5bcacafa057cdb186879911466697d5d5391772ce4dc60c38c778cf5dcb393767c1e633d7706a8f73cc61b1236c91891abe7156913770d5d)
(k 9 18 0xb11860cfb3225cff5dc1e252aea2eac28469c55b45d4b6b2a1d15e45b4db6242ce3fd5f37c37e33e6cd2f19f625690ff61c1915b4db1ca35433c498c71aa2fc6ecdb16e718c890d60c61c6d98b32218338c6d9af2dd2319f0714e343438dd535ab6af21b61be2dce30db48cb3ae2af82fc33c498db38c5b8729e337691abe615394fc67c91837c1aa918e31beb4abe9f8e890d5d4bea6e1e236c3fd770c5091abe4dca103998a1e6162638951826682d3c457c57cc18cd2ee918c53241c6bb8394678e35dd9f1692beb38b697f2ced98bc9996b448cb48f10f12beb38bf68448c5bae21c657cc396760c19ecf8df17ec491a2fe48cd68b732e3763e271abe6846f4508f11b66b589078b125e58371431c26cb8ad22ee5bcc18e32be2dc6da4646cd54fd5d03ecbe8c942c9186483046791a1a5104bf21aae9d6060912858b721a87aee1be48d5f30656c1c225ccf8679f634c704eb0d53dcd2a460694eb33e70a4642c77aee0f62dc6f8ef57c246cfb06b781935dd69142324d299a434beaea0bb9c234cc18ff1de42d3738233eaf848cbb93738a6689d18a6541debb95f1a60eb48c598d35bc8d73457c67d6f64426ebb90f2bed297d4e45dcb395f3225f467c3fc5b8fb1d638c38cd55dc57d5b2ce9ba66085ad2c996f4bd59)
)
)
)
(br 182
(br 106
(k 9 19 0x67d692cea3857d9f013a2c4629be335692c2cfa8e0c15a4c8a620d32c2a3936d680b79362eeedb5a624dfad2695470f6a7eafb322be59cad8f31be51d711a528e57d330918459baa38cfabe0dd3daafb325c5431872ce5dc61c2d2799be6dd4709b09b4fccf98d2f6b8a821131f73aa6fc669e650c8b8c95a445cd302b2798e15bcbda8e9188babe05f89119aa38c95a42355b4c42d2a39172ce56caf8d34cc87861d5b28e26ccf857cd092232466ad2a08ac8b38cd1232b27195f2fc314c70f333c6e82b29195f12671a1e17e314ac8c937d3f43461cbb8ca8cf59c45c67abe0bf1bad68f722637e1b644cdd2b60e2afed68c4a26b48d326c60cbfbda113374384799a6678ad8d69c53126556915b177312325691baeb8b48dd34c44dc367c60c7b9c30dd282898b49e6c3844c7b9750f33f56f0bf0ad18a798db1a6cf85bd7f33d231690dd1868b8db246afa8e0bf67c65c7b83dc799237c448e01332bf9955a4afab24c474c6795f13e3c46d867c4d97e10d2d265c9b18e67cc904899e26cc399f18e789e60910cbab2b4b7a57d0b03344697e314f31ba3c4718b70e333d234fd5d)
(k 9 20 0x3fca327e28e5041a47d96eb0873cb4a8e5dcb79671f64c49fa360db961322648dd5a4b38e10f699f59c4d8ef03acad936392cfa823e2134f089b33eb48e999f1ba91a8e1d35a47d9410cd1ba38d234fc98939574504918bd9672c20f337c784e48df45d5d324709021a12fc147384bf1326e8b71a13fa754c92a422e3dc9997b504cd90f322b89fa1476d4de8a0b1216657c1c54146c0df28ceda8eb08c12b20fb1d66f91b4fc23470a722b23ec1952d2a39672de28e9995938416f2c5232d26793f1a6798374de9a10d68713cc215895a5470c91a66255b03245f946a3ac23eaaf8b4ab22d257d6f051c5f9e6b38cd312564c195f4fcdf0668cf37c1f66f9e64cc589821231e64fcaf99a2c43fc9f8f359c57ccd9475648ba8611a2ce57c5b97733c6f51708d3cc282759629ca1a11751c19a798504ad99a618b719277828e3d89721638aafad21e6b794327207b3cc8595f1673ed3f1666f837c77b3e1a6798b724660c28e5f98316e6f49199275814648ceb1f659cc90df1d63ec879866e9fa628af9a11825a457459cb095d266504b4b5a064b5a6f8eb2728698a77575)
)
(br 126
(br 161
(k 7 12 0xc31e648c758628ef0c93ac3cc7b9aa3946bcc996733e698bfa46baad216f0a93ac6fa8e0b7a4615a648fb5d4f71692de7793f5841ca7d9170e534c918719aa1aa64891a1618244abe12f1aa3941f6d99231aabaabe59d8d)
(br 163
(k 9 21 0x2ce36e13f1ee67d6126ec38bb92f64cad8c9ace35ac4ad236648d7b0625ad584bd93f31659c98ade30e64d33048c64b265dcb7ad24ccbdae21c22a4609b30e11d63746991a0e1504316508ad1d69186b4cfba22b4d30e20eb38477a6e2c42dc4d8a32363ac67cdb1866e8798db0c18f32fce116e10e384759a648c1ee3ace14dc5a49b8fa8cf9bf28ceb0f72824b85fa461236cd3f3241ee7592317e45c48c519b61466f86f9a619234c6da366e90a0cb9d664845c6b37c6982d25088f0f6648bf36c5488906f9925683346d8d31347788f17e588284db26e4a84a2363cc3ac6d86696734c59d831861d834c4a8d61646f1890c965d3f0e124634c568b1224456545a411e1442c9e60d67b8df67c0b13cc5197e236648d326c3dc34cdf4dc26c33e4dcbfa4660ca322e30c8d8b39a61326f9ba6a834c6f9e61d63bc6f98632405f99b28cdf26e3d8971a648c2f6649d60df3248b9baca86f8dd0eb1de3cc5a4918dd4fd9534a228b486f8668df3cc8bb3e0b12846991726c9bb8a0c732659cf306ea2e27cdf354c50374df26e48c638b399334d170bf1322a4629d6306779caae85a46d8790fa3dcb113226e3bcc519f1024dc3ea434eb1f52824dc3acd33bc8b98a1b64a8b48d32363dcd50ec2465a4b78973cc314ae9d634c1bd30c3998a18634c4f9aa6f8de1be3ac48c434eb15aca88686d1322443e9aa1aa34a4dc7799a1cc950cd1b617e6f94a518b485f923294d68c122416734c758ef069a2e6fad272aea0a5137694988bd83ccdf3159f1670c943426e67cb3bc25c4a565569033eea9372ce5c4a55845855f4cc5fc989675bc26e36ccd16937c758c10df22e0d327cbd9de62aea12f2f65bcb399f0ef5dd693957d)
(k 8 18 0x9b89ba5e57c26e3bd770cd2d22d26a9d5272714204634ff8d55dcd986fb3e14a449915d55f0dd1aa3246f90f0f32d2366afaea4e5670cd073d7b16eca97f18a5d434cd548c33e3bcd32ea37d170625693850b1751372166289b9aaaf836c798950df2f64086ebda2eecf834c5edb345d372eaca83dd371e638cd513722e3ccc559d5d19316725e5eccf9895a4b093913713767c6d8bf8bba2eb3abaad89b89c97b0df31479ace2463bc9b98923622e30c9198aad8315331676b4b8aeabea821775ecb7879b3e1c6504cd1b6644c689b89b1950b11c66a88598a6682fe71a163541aa3ac71aee79b3e32a35448d890e4b1267cb8afe6d81e625d7f0f32fc6e85fb363bd7730ec1aba064a82798db2e260c97ace1d3272192869853cc1b35a5854bd5b0394db19221660cc505b8db48c8d8df3555d57d3f)
)
)
(br 186
(k 8 16 0x564a59a5048cc71a6788e322637c7b83dcc90918c91f4bdb4aa38488e31ee5ec78837c678f15ec918b73141f5a52bea0931065c8b2ce6cdc312357c69a966a857cc50c50f2055cd1ca0f314222437c392140e4a587da867d4c114b106388408ff28651cd109189720428e33cad114689ca3ea33c519593156907932457c45c9b8718df57d4b17b2bea3834c718f75a543034c5fad27998a0db1f551c9b9430ec5c4c1946d28569132b2146264a19593cc6d8b11ee6484c95f644d51692b22f61be3dc30881142648758db48d4717b1d656537161142394c8a72ca8389612725645846089cb425c45881e451c5a54b1c4df324c55f50d)
(br 190
(k 8 15 0xa5937392ac92f3c25845653914b0568f31c26299a4c49c9410e0ad24e5596d44cca59590c328e3cc518a5ac225e26e67cdf16128c66a823662be97961564584af9594e4c575452c19e19e3c8a598252ad218b1ee61d4b58452c5ba661474bd370c59be3ccb08978314251c23889929541272d2818a125692b25849c99aca87d43cc314708dd505d51c958452d390e0baa4e55917b1146d0c517756c6e961272d2b0a2265fcc49770b49474bd5919f0314c35a46da5e34d4b1a52be1862be978d3146a59592f6b09331770ff4cc59ca319118a65d594e4e5)
(br 114
(k 8 17 0x5293f5840b72946a9f1564b0ad212f18ab0836636c6a8df2fcc9ad248d4726e11716eb48cd9873ec6992350cbc86856728e644b796116950d591612b29cb2a27e189286afad24c49b97905fd4326e355695658d05a46e97e34d472f21fe57cc181223c50b4fcb395f354ad835a598bd8c39466e8439de354df51c98afe07fab21bac1838471b86af8c1b3e35461c6a8698fb3858937d4b0b49ba354354d31774dc7d8a386eb063554b584564c18bc97f57cad83126eb5a7342de61cc49832f259df5234cab3e1955dd7b4e55d)
(br 134
(br 198
(k 6 12 0x9f9693223841894fca189fb365e56115f5c42fe62cbbabeb489b95f575a51591c2c2843ccf9332f6af9672ba2be3dd371232be43d5905b9431e69190f4fcd5)
(k 9 19 0x76de95a44bc1aa5ed4159d3f14139a69460a7217f336685412e21c261c7bac217131470ad2a5844d693b237ae08b097b1624fc9cb122c2d084e47992f504b0aee1b31a6105690df16234d4b5c55b16717726e2d25dc4dcd52c27087acc998a355971a6a583fc52c648b39aa67cf31d662a7e07598a34c4c9ba7353956417b28e6293f09d14a6f5890cd1c227456cc98ada7e629e6b4814625cff1e63ac1c26689d2956950cbc8d98a09b314762451d5b5a4c38669db14725e624c5ad2a185a491a8644808444a86624adade1893146e8cf192334625b34fd61035ac989bb16b395b5a4bc8b493732e4fd6f56418ab098916f56468a7206e8e14bd411e65bcbc97126605f92f4fcc498a3856112f4dc275390cb98a4dc9cab2c2866827e978f35a4c503b112a18668dd09f9476cc59cb794727ea19895a444ac2062a8e4fc62d435a4f6ab218a3453911407d8791c4569c200d2ce564691466e93a1e62865187185f8d321e5649b9433849795a2863746289266838c6d99a9c92a14103ccdf2de625470adbe2785415a45a54313f26627ea18a3312b08bc84fd855a4b7ab2de8ac9911472b65e45bd593840795a4e1504648b1334d565417f504e10ff1b634c709ba0b7714a593f06091a114f309f9ba36d392545644f98927e0508da389593cc6086fac24e4304678d334a38422e3fce11a64fcf30911d6306402d0971312519be0af96e625d536a68539234504a38bfb062fea5c1a628a08ff27e0b497b56cb39464c4ac81855a4b79833126f98a9f8993cc59ced84a96f624d98451122ce62cc4a7eb082dcac98a345396541e6b397f2ee2f67b8bd95b1ee16e5fd130c50b3ad2704bf12e79a8e0694edade19ebd9e63746da8e918bfabe24632e26cf32beac8afa620694bf3cc6da8e14634d172be3dd4b0df1c234d37017eb398a798e32be3753f3555d)
)
(k 9 22 0x44c518f11fe46844cd997b235b504fc7f89259c8b91a8d8e093f0f61d527c758e09375ecdf11416646cff3041beb3891989146385471890a36b53729635a64cc4a7eb0860cc59892eeea8eb4e50684289d14731219e30c30cc937c6088ae287f851a8e11460d3f09bb6637cc48c48db4fc22ac22ee3065c460d7b11335ab4a8e4c42eecb94108a224c4a7e8db2a1be3045fc89851a965843348ba364e4ac91ad28f29a909f94b724f2b122ded08a5b062feac8684f48795843666253f46d9505ac2830c4d88d51c9b93f19f11a6d46284535a9c86195f1522f6584fa8c3234229ad304bf8ad93f2962de6549fb0a26c46a364a8648db0d303255b1266299f18e33c709e6b397f2462b6bb812a5b88d3744b8cf3dc33d5f04d8911675a4cf8a337c2822fca30b744cf709b18a6bc2cc59d7b34a6246297e0de4b8b389719e699e617f22660cf722e069946694cd3cd870bd8d33342decf8cf62c3dc518cf5843dc334385c567d7f48c1671225a51b37d5f51c2be8b8f74c41c65fccfa4659cbb85ba2e57c2fcbd89b1be45c89a8e56d37028c5d9ee38ce118a16f31d0b2be1be8d8699cd0919c265c69ad2694f356451c6795f0c19ba2fce31b61a112a2c4ac8c917e629e61e638c18e399e24dcafa160c199f5fce31ba31418e458bf3ccafa469f86fd690a3a2e246374f719e38c3cc519be4dce1051c89ad245cdf0a391659c8b9e662845cc388baee668e307999eb388ba6e698718cf24626d5f0df0a393e3849199e26c9b9222be1be2fe7998351cb38c48e11e62ce65ce39468b827d131c238d3770c28e36d8908e07b3cce108b8cf3cc9fa4657d9f52cd5)
)
)
)
)
)
)
)
)
)
)
)
(br 220
(br 192
(br 126
(k 7 16 0xdb24a12a494c29e6b48af8d098a59c18757d252dab499512522e8da861ba2d41e66286d864ca516abea1a2d6c2a9e988494c2a9e45d330eb246ba85bcb5a9e9a821629486afa25ec29255a499a6e0c535a3aa6942c4c516a61c97afa494bb9353266154f4e416b0dabe8a908b98a4955f246b68af96d26eba83046eabe6f51b06b4ef314729a512ab4a8e0419870d2254d2b6a36e59ce55a53d)
(br 158
(k 9 16 0x24a4fc1a638c6e9d51896b5b512f2d672ad206ead61ca33470a5e32a56b620e15a49b85a46e9ca654df6245ac4352f5d421ad898917d5d4f31a51c26c4568b68ef152ba98546c3fc5a83c50f30e5a45299a2e426c6982d45ca16624b3ad24fce5137385250ff07f8ad14a7287f9b33346ea6e0c29fe36cdd2163bd0f4e55b037472b126941a672b62b4a860c9b824dc87a4a38235a24a37ccf90f3958912533e6c5a130a37e4d4ad9315f56706f52530a56c614eb38445cd30cd3bc495430b3a4a43cda9a5625771371d53bcc490d0d0a6a2a43fd4331219ad890f59d750e52725d4c2865db117d67d675bc50c06b4d28e2709be72b1246cd885dc3a8db394678f312a929855a54b038ad21bf5a4a51675ac8d8708b51ba5f4789ca2de60cb387086d34a199654c69d5334868289d533e14667c6534a374e54dc34abb9832debe8695772b642c77a1e9c81de4692a66431ccf9771d6694c897d16a708588589c272a4a4d559)
(br 154
(k 8 15 0xb395f2862be33cc2a4a13752c48d43326ac86084a9c29c8a5872a4633c66cafb0aba832e37d250b90df3257557c64d4f05289f1866f8cf0e2a9650ce116a1e630aba94332559434192ac84c54b2de53ca186090d565ad32a6948d092852d853145a8ba992acb7a29e4940c26d539185304868f11caacb1a18b30ea596b1ad57c3c6a586d5af326b59753220cf352a799157cb7a72be83fd231d636cf199b2622721b66089c9251256fccd9893ac5accf17f48d4f098abe0c5234f151d6d)
(br 182
(k 8 18 0x24a8698523604b3ac568e119a1b321e1bec1b3e694cb870b3221e34c62a1aad9850b519a91a7237e4344699b10d19a234cb9fe3bc31260cf317d0e157c5ed0b30692a9e999310609c60cd25e1c6678eb1b6878f10cd19e36c1683fccd2343a848dbb312d685f8e32d433c7d8669c637d0d57c1e2c18b3a4668431cb3ad6a7a4a0d695a435256153f0708c357c698ba86f94f1b6324ba9dd30470a1a27e5a4d09992b45a40fb57cbd8a337c7086f8ff3ad0d315430c516a33e16a3353f3426b55f0a927e624348b135a7892351c0db4e54f3121891463ac7f98aa182353956cdd)
(k 9 22 0x5a4714978df4fc71543564c48644a383a6bb8f7384608cf03bc67aee4dc6d17f1b63cce992a66a9617764d336b4645bd1771ee8682be6f8e3066ab2ca87514a869c10dab4a4a12a1b5254ca92516a868af812f57cc184fcef2165288d7046d14f435253347140e270b2a2d5596340bf9c2dea965a41be29492abe0528da79870a5e2fe4284dc6995a30c3ca4a2d55943415f5fc5ec5aa5eac9b131421a929596358509f0df1de6280b51122e5bb4941be3ccc124a3858979429634d251e50d0624b56d4d2b5a51c39a14b2941e88d027d4b294469c214b38478c859a65ab8233264dad1b40ada9662a5e3260f337d4b2053845aa4a86ab21826c4cd5f40ef19e4bc2c54726ed68869cd5a52509f8d321e4dd252b2c6843559038456ab292a96c282e459c33d9732636cb14941121915dc326bb92f4dd4b495590629d6a3afa728c48caa8627eac8853740d2918189294f325e2d4c115a39ad8afa4fc4bd85189655310cf1c21af32262c6d9671be1c2e98da254cd08d38272877d676d48685ecad90f434b5b2a3743945ddad0eb17b37c3ba2d4b139487a1a1375dcdd6140b7374af94a2c58d34a246644494ea8e119a395671772ceb786cd672ee64412f1fe728a11ba1e59119f2964bc9bb161ba5dd6743559058959294568694929d63bc1e66f8ef1b4c50719825a86646d38459cbb96f2be668bb9173754f5f53903c8b51ca57cb39896b45286bcc59cd36a6b5595f47345295933229657dad34a668be8182a18cf6a4bf99157c81434c734c8abe6247508a6555b14b1cd12f22ec297957c1ca5f55b2fe6153717f50d5943575)
)
)
)
)
(br 172
(br 158
(k 8 21 0x3247793710a66ad22d2d298510b1c205f9c244d6f326214858b74bc1122b56910b2956b04514a5fd433946d4c288d6342b4758f34d4114d688d0b72b50f017e798ef2949799a1a2214e4b2a6142c4d68ad14a3bc5b856a863c4e54fc8d87c41ead25f478a8a2fa214da9a530a5140cd4dc5dddd1a6c88fb1e25f4e54e43cc385432de4e44a99510a1e69a9451e23886895f10a0f31c2bb8c1abe6684f9bd0de8f71b459caf90a688878f715f1933bc798f75dc664c9afe66ad206d1c15a4b112a728879671c251c254e551525)
(br 154
(k 8 16 0xf721633d6f4dc66c87a8a6a89c88528a1be2ce48d391c25158d0df1a621466c678a2891b1a314c30628450423588705a4f9c214b30c4283fc61a961869b9be1ee3cccf304a10cf1a62de2eaa5865d0f514d51023c85d4af90f52c1be9bade2de65c7d99121ea29925680678c13550f22eb5a8a1bd31a3bd375bca5844c7bb1a67c6854b5fc9285bcbf98d37c758d30ad18a72a72468384468d11bd2ea704c53229c8d55b40eb5d432475af2a583247b8e14dc758cf9c13cd6f0d14e50d)
(br 182
(k 6 14 0xa10852ea1d69c98a1a52726286b4c55d49981debb9bd43c69887a4665456d753345d5474941eebf9772be34c8d9333546546a9ba09148c6e95f21e6553f)
(br 146
(k 9 20 0x205772f21a51ca35577306326a38214e11860853ac7798a324d28e50f73554b2cecc81aa33c385991bb67cdba962fc649910f71de324628e53ecd2aee06ab821935dcc1b32394d2a1eb5858af2a2818a304eb2163fc778e532243d770cb98367c87abe9c837c7598a2c4648d5097102728729121a11b4224e55fc354f75a43825e4b39ad4dc1ca254689796941ca3bd0f0fa322688c56654b087a463324cd831a6068827c4a942cc9c232677a1e1e631533050a1633c798f71de1f4345bd67d7718357d390cc95f3143c8c903a69575079b2e5d42fe77aee3dc246588810c9a1e34ca595f3bc6a8ff0c9aee2ccbf9c637c7ba6e0e31de5d4a5a6e56caf9674cd693341c28241a2c89858141518a18aba8664d68da2047d040a369c2315992727b4d291a1ed382588c50fa72afa16e34c1ca978eb09b8fb1e64bd772fa724e11a6a596701b6878df52d6957c2eea58df1fe3dcb38bbabe60d430758e31eebb8e2af257d4710f10f5dcaf97d4e47c4d697d5d50d)
(k 9 21 0xd550cb48e538a13f2be394d55bc50d390cba6e7049f9431c14e459c9f9435a5952961773264fc1a68b8ff25e60c6f9432f2a58b5a1e2862865ac6f922b48618619023fcf12b458825e3dd8b38408f306469c25e45ba1e1772163690f3242d65e50f34c4bcbcb220e343c7b8f30f750c69a9611a067867a7e43c8d42ce51a678887859c879e27286d332c69aa19336eb48c5a965bc0a538479aee0509c23cc75aeea5b3212f59cd50d52de59cb4b5a1d63320f4b49c23c4608d52540a59696f46991a3c4911627298a14a21e6a8a18d5304f899104fcc15dcc190f0856445ac1ee6aaee0bba8622be2b4b3210f18237c8d38a354b5828c568c10f73546f9066ed691b43846a86a90a3042ce1fe3dc6aaeeb486a8d343c6d06ab32c88568d318a3556f704224629ca6ea8a2965a44fca590f1ee10f7e4e11e26a86a9691c24e4e5064ce13ba2dd671af2ce1a6384ad078a1e61ad632666cd2a726e852833cd0a1e6a8e56342d2142314648bf94a2d2684d5814745bd1caa598d0dd192354afa7e1ca9ca1ac28da8b49993349c819770cbb879b32e098a115451693325149c9cabe852cc28719bd33227c7b96f354ca80f4789390e46a8c5394ad2fa0a1be2628d11923945dc7b8d32864dcd50bfa8651cb79f165405692f37d5f3157d43575)
)
)
)
)
(br 165
(br 180
(k 8 16 0x15f2948515f1a2ba82b4ff2be45c17f2ea588bfb5a4485289115a709be7291b042b4a286728bd838c7b9aabb9475d45fc9799735a2945d4c5abec285fcc51bf051cff182628cd3cda530a1a537c66a5e1b337c75aea1d72de36d2f1d3342ba9cabea1a2ce1ca615971c31ca69448d6762c39450d8b2466dc59d7b67c2f64dce30c53ec97850ce33667786890d1f66481a1284e98c91c67799a11a759e61c63147b99e1e6664648f11ca3dca18878cf57c629aabb8e08e50e52346ab120c129462836a8691a1f5a53da5d415f5ecf493d19e19e919620978eb2be46af648c8698a1f46d9cabea4a0be92f0865bcdf0f31fe5dcef0288791c4569c23686092a02b58b31470a5e15a4bc69a86728a1a7a10f0879ca665b3192bb872b426a8366314ef1923cc678d50d53dd770cf1925f52f49545)
(k 9 19 0x7289c8e525e114d695abb8bdb0626a1876fc45d850699e63057719746c1beeb8c5495450cf9c24d53d21a13519e6fc9999f4e4614df1355fce513d2ee668729250e11be0da15a549e649472a8a28a98830e59dbf514d28d8afe4953525eadafa1ca30a1ca7255b4f4d2b120e7ab66a856cdf1c215b28c6857f1626aa1a6249ea822b65f4989b30f31aa4dc9297f6945f43fc2ee60c8d494e5060cd525e568e524ac28c983e99b0c11c2324ad051ace6a9e69aa8abc8bd8ef21a5f49799b30635a18b28e6a4a366c30c6a8a3b165698315b3662b4c198b35abea6a24a366b3837c6d3949a9ad25e0cf09a9464bcdf1de628c1187067b36b39aa3942fa354e518a2a4d69e213519e7291256a8a2fa0a5664c29de2ce744cda6a50d3d13d5057501fc9997d2b69aaea624bc9310beb623accfa7a17551c6fd7d30a0369de4d4baafaada8ab7837ce50d8b16d28cd1ad1ca37c678be8814343523ecbfa1a1f45eccd95a9aaea34a4d4928494569a143c36e729d66c5754f410d7d4df1e2494434758ad3629eb0a07da7a728c56249881aa644288c17d46946c4ad50cbf84686ab625d5254d57906a8708db4bd0d5055f)
)
(br 175
(k 9 26 0xd68e992335a665753f43f436e728c11a227c91b3e5d4b38c71233fd250e50df494ba86259f2ead2a1ab486dcc38629de3fd6d1cab78b58bd9e33ea286868cc90d6cd75382169382d28b48fa9fa775755b492a8e28e1a52d25d4778e131451d251aab6a660db21a4943d8f11f6b4870d0d3745d4eb4bc61472a621fa5b45b4df24a16e304354728952eab796750c87a6a1b35a4999254dc2fe5d50d236ad8ad81bec397756d250db0df56d350304ad95a18ab6a6a434395ad5d42b692b125f5390b392f06dcd29fa719336145ecdf9771aa1beb385b9673666d81ca3346db1a3f52321a5ed9f25e92ad21be3446486f8ef19226638c27ca923467ce4b5a6686d9fa0b4bca244369fa34448c678df434d55b53f1851ca6449a83bd851ca4d4fd25e19a1be334a5038ccd332325b73f416737c7fcf290a2ecb10df1c2568709e53ea669a50e105d9be2fd871d643ca51b71be5dccfb5a7286dd0f1e237c36e6f8f161d850e9b663acc38f8b3e4357518b30e37c6dc4f9c167d255a4254668fd097ba61c12d652a8644c698cfb5a72870d8b226c28cc9a930aba8e8a6ab78928ff15a37c37c5693e19e868b70d11b63c4494c950d3f1b333e1ca3ad0292529539033cad067d8b366b49be7288583e90d040a5e2948595a2dce55d41cad99834e44c5350fb0fa2ea384a511a92afa9e8708489aa1392d2e281c2628999226345893f434d55b42d2814c69be2264fd2f6143146a9773423ad750cf88525e37ccd1e214aba9854f541)
(br 173
(k 9 21 0x1473ccc9af65bcc480a5382625b332ab493f505851475e4505311955f4354e2879a7e2faa39955b45f5750a51022c4b68950c51a6baa721e61be33cc91990e08a35f567085afaba8da1be3ac7d2da0a35f48798323466495095177382664c28a0b225a437e229851525dd7d46c5f4a091305499961c61c52b0a5a46fd7d5acdf07faee60c21e61ca094ac2a726e8b58c397728260d9908797b3225dc6d7042d666cb4ace1175ad872de5dc3147890b2ea87885a7ec29aaa284bc186978dd246a3ad23543c466c30e59c7f95a78aea2ac59ca39a61a66e8788698e15acd551411a375454e4e51891d63c421a355892d6b485d4b688d342654c18d53a2c3831cbd9e23a287ace17b5f4b69b71836957703c45f8d359c85afa6f85ac8d4fd4514551c9193717b34a34c858306708eb1b6878f132ab698930a9ca4a16b2fa625691a515234c2d251ca52facc96721aba85a4e16142d2704cd1e23852528a04bc852c46689795a31292ad264478cb79bf312056baebaa5e1121443ea4abe9390ef1522ac85939294e54f42cea28e531242cba9250c38c117b33e5bcd5272b68234df1e6be93d3c4918b5a6e4cd35)
(br 163
(k 9 21 0x1be3341be15237c5dd2f3754527abe93f3125e49b9230f71d659c177294728c51d661cbd9fac985e40e89f312528c497930e729be0c561cc4bda1ee33650467cb398a6fb7a26e3cc1be3dccd9773f4a51ca2f6628c9b0e1923f43caf26689b8e308a3ac17e609950eb1be654c56b434c63834cdf34a618db39408119abdc0250c36c729431423443cc6f8eb315950793250d5d419337da519a1be3cd2f0705b52f659d0d3321de3ac37c7599967cc53f425ebd9971a2ca83bc6f8da2f63cc75a1a295750c9a5e624bb8d2869b26314fd3957d0bf038a1a649991a21926646899a0e136e664fd12a214688f49b72fa66b4a022b325f4cd21aba87e8568cd38a3a6d697d34c4fcc397e72a7a0c51ba42818a39469af60e55ecd9aeab393d1671a6bc98737c5d4bc933366f6834d6727a0df314608896b4384608c918af485688d16e3146e9ca19b3ba6b467cd359cbe93d30ee0b261823246e8c5695455a42f61d63dcfd1673ccc4891862992a1818abb99f6947282ce97af6caafa1c23443ea649433365282ee69b266eca19ca9ead20395c164cfd04ccc99c31a6bdad266d673221a6bca8a5d41fa9ba6ab782f676cc92deb48a907e88699a4cc3f59519f7156937a6285f50d1a2d28778df1d66540cd6b440ad286aea0db96f6b4609992fab494105a5991142fa229526e85d5ad2fa2a4c5514929355b45dc678df0e483fda137d453743f46297514a334c493d5049b8da9a5102654f48e506f9ba3f4bca8a1370ef394fd19aba8d10a2bd2071b125f4bf17d34c9f9ca0812942145f4bf17d34ce57053d5a56b)
(br 160
(k 6 15 0x8a28436ca515a2ee64c128793546e85188b92f64c7892a20454865cbd8ad5a5ad0a33826dd9932a1aac886a9ad2da8a4448f15d41a637c708f1354d684e44296b254f29dd0d31c2794d537585)
(k 9 21 0x294ad1aa728c526a26a3556d27a7889a8d52f24687e87098a508166708c11be30c728f15ec3f51b2de4fc6a97e0df28c9f8f10df1b69a8d53242949f8b69b626a1fab69c23942ee7f57926a26ab69e2c88468e19930873be6fcdf1ee7d8d08c10cd9d126a569cb1863c46ab0a5b56b08d1e297864c7f93f3946496d60c326c28e51e230a9e88d322cab0e1172cc66c5699e336bb9a632a0d51c2468f13941bc6bd6b4d438c9c86d8c91c21351e4528c92b5930704a53f46ab32634728f10fd1ca9eb0a16b1822b4d093932a9a9770e534c9e8718e53f5751832d616b5dcd6b326f4d08a926ab6a1e402392834a918b0dbad63fc5998b192bb9bd20161d99061af64e4c99d132a3261832d6708c51fa5285d8d984ab62704830d2684d532a87837ca51aa34cf117b326342056a26e89cb65c855c13bab5b0ec28c1b226e8b58708c51ca7f8df0c54bc33c8d02c4a519e708db0ff92e72a1e1fa18a7089786b37c5199219708d5edd72da4d4f105ed851af664224e530c394665d75dc1ca1ca628a3226eb8bd8a33252f374664e58368c50c53949ab421ca3f43aecc9bac88a20c738411b60c798cf37c5498a18a2b4f68df1466486845497730a6296d27a2b4f118736230678c9c8f15ec294229c1654dd27c46c67dbf16237e799ad1850f35dcdfa2e24a4e50f34c0f11ba70d2f35ebd8e38f09955ecb6872a6ac1adebe8d98204fd0ad3946d9f631664d0f0d691a7881e262b626e8df99722e0e1ade97af64cc7b5b35f46ec3f40b71c2ca95a979251aa72861d2f0d9af6db9bf705a11e936632e5bde166c33262ca197631666ca30e55ec33c698324d345c998f31c61ba38cd6881051394ff64c2f6186a18d51a672838c6291a50c699ad254f15dd69)
)
)
)
)
)
)
)
(br 227
(br 206
(br 154
(br 165
(k 8 17 0x5dc5dc6c4d299f4e4b7857d9f2f64c4759be64c304305393cd7d0728e35dccd8a1177324788bf9775f41a2394df0ff13237d390e31ca6a8c10c10529c639577494304a3877a2e448f157c68424aa18df57c75adeba8c8845c6d9665dd7d062afa3c5855142f63c4759be2642f66f95a1432fe378879e26a8df9333cd710cb8325f51aac197733668478aea17f1bc788e12f61870a27f96f1bf2fea38faa2e1d6cd9e628e3acbb9374957d0bd8ff51c8b87597b37c1c6bd9333557156c2de7b87fa6e57c6bcc99852b6326b893767c0c53fc708c91aabb96f5141c64e4ff1e62fc604b89751e68b8f74cc0e164c6657f5dcc09712ea1aa608c88f72b40a2688f11c29ca1eac83c5931ca0e343c7bafe09f2f6754f115a1b4fa9591d62b2226a28a3b3e5ed7f37c0d551c6d8b3a46c9865cda9831368794733e5ed7f07ba8e57cdf4955d)
(k 9 19 0x19b17f1e6919fe34c3fd5f03246a879daf32e3bd6b17759cc71bec98d286a9e2384122b59833dc778df5bc1aa2b4509b75bc7457563457c48c6f95f5bd9f0788e503d8b7575255dcc1a1e30664cbb95b0df57c3845b99343ccd84ccc995a314fb0c53a2e685bd231a64cc7d85290d0ad634ea9a2c885b4c731a43cf10ad9cad2a72ac811a3945bdc137c44ace0b596f37d5903cd5959c469aa1be6295b03156737c608f35f46a459da115b336684d51bf6456d061cc537c684ac98225467c7b9592fe6aaba7880f3614df33e5ec1e6324c8b36c987998e2fa314cf59c33c7e9ee3bc999773ec31a5fc9c8c297d3f5670ad1913556d0fd5750f5143949b860c699c33bc7f8cf97531a89abe604b385dcc91a257c56c284e10db192609fa0af9be604c92b41be2c4f11322dc428ad1fa72aba0c10f72feb79be0c35bc698fb49479ab21fa1a638cae8c91cf33e61ce198b2f6615252faaf83d8728cf575672b287a7a2463ac698df0cf9d63057512305dd9348cc70b6a46cf8df1f634cafab20d31753249e8b71c236cef2461253c4ff5bcbd816e5dc6d9593fc7b9673ed331771925b42d661d6d3c43dcc899f077b267d9a55654550c67cc99c12de1d61a63fc8983f4a1b061fac59d6b797b0bf97e99abe2ea59cb583dc44af62ee56cfd0508c9304898d367c5bc5dccdb2618a3f4df3ad5d4dd47)
)
(br 162
(br 172
(br 200
(k 7 16 0xe6afe654c68d68d334a42ccaade60cbe8428df10f1be6a867cfb21e92845cf71c63ec6d8970ce67d430b3a5e45ca39772de33c8796e2ee382b7b4a0e51c69f9332de5f50b1de528b79770d9a5e1664bcd524a24a4bd771ba708b786a9255dda51773bc3549fa165f84f4e10bf1a61f4648f1354f3)
(k 9 22 0x17f27a2ce4bc408e52fe6f5430a3b265fc7bb665f43ce6dcb799f5a43266957717760cbabaa13a2b46a8f127a33650cde99f32e694dd344408b48cb873234ee8de98a13a2b4be9251aa709ca1933ae735b33861aad290b575d909f8ba96750ccb95d66c65c5dd5d52c3aa575772d6d28db9672ea5addd085bba65cd2afae486e8286e98c95dcbaa9625e754b38d99af0e98e564cd78384856dddd5dc72dbd1bf71450ccb8cb87f8df50c5bb7e7bd7f2eab4852db335e4bc85afa1472b6205772fad2b321672eec987285295d31414a3545ac9996f2dd9716716f4bce105d9e937ebf8c99e35dd43374316614bf8d106a9e66f85dc97b16fe9c21be6b4ef2fc59cb78ef045cb364cb7aee0f3336b396b614d35a40da9c26b4cdace4fcadad270d0f07a4e29ad0e11eedfafe0f74bc15a72a2e3cd8b5a43745f8f3166bb837450c9d35abb99f2ba56dfd1ad3fab7a9615d27a27a56ccf102bb8374a538a2ee6aad60528d55ddd72966fd6f0d52d2c2b4a2166544e8b787788b9be494978f352c2de369f619e3bc799a66284c86299549456844a5e7282dccab2e694698e11826eafae08286bb97f64c5dc9f9676343946aaea0ae9c23dd672664fca1875c4951b41a234114d31aac99331ee4fcdeaee6dc37e4bd8b5bc5759509717e1a22865bcdd3ec3846a9ca6b57f15b2fe654d69b75d56908595b5dcba97f25e4fc6cc25e46d6919270ace8786b4166c9baa724755bd3766dc64aee56c382df9ad39abf9831ad3826fd6f1775d4c295d52da117f2ce10b38227ca190f1a6c98a19832cec6821e3dcd51ca56aeacd834c9999343cb58a19f6286c6b4a5bc3bc33219cd2aee34d4352dd1)
)
(br 165
(k 9 19 0x355973421a161567077ad2bf9872f63626846983dc8b8d54bc684255d335a7983cd2f19c274468dd9ba25e729a53fc4bc92902325695dc0ee98ae099935a3bd7f27a1771e6354d99c234d670b31c635435a354eb9b51a62b4d9ace4f4f35ed470bd9ad1debf8494798d519c1e65ec928d32cc64ba6bbb222d25ec3ac7f87f86fa8e8d8a39e613e9783ccc29c25ecd9ace6284527a2ce2f69c92f3941e634d671ca2d26d92f4957d07f8bdace324c516924a4bce50a514725e43c3cc719463c4d51693222f6be9ca224ad05a4df39456a7aba9830798d3142bd8978f30c94957730a16951c7f9770f34bd7d2ea60d6f03ccff0f345c69aee2eecd86f4d8aeec18628314df1a628c71a3614651c34c7095a1e2609e63941caa396f21e36d255f40d98815f4e159c8b8cd8d51e6694cb86291b1823cd7d51c37cb396f30a6997b5a41ca548d315a17b5f4c517b3557556c1c6355471fe1fe355832ee0ff2342281debb98b22e60c6491a628d51128d8c197b2ce684b48648f72d2355774955d)
(br 174
(k 9 18 0xb49852f65fccf8ff1951b635432a6d8b73f49cace2ced087146a9b63fc8591b4fc3265ed672fe4fc49445c6f8f73541ee6a86fcfd226d09ba32664867d1737e5bc779a6c38c3b5e08d1e2254dd01eeeb99f61dd12de6ab4a13d33e8589e86cda159c7bb36016992e2b4a7d83aee081f44a9fa394b10229ee3268b93f66dc511732e684b793f35467cc399b27ecaad21a1374788e115a089afe7b93f71405a6e93f17b59e0d16722646cc51b31132d233cf732e46c9f9aaa0ad608b9fa4e5672f6d681d6648e13f4728d999b0648cf1c63154117b5a60d0ff1fa2dcb5b2ab383f49c92538cb79ee22e0b4ad6719ee6a85ec9fb6674cb7b5abb81b6ad946634859ad17732661c21e3dc8b8c9b367e8a08d55b464db359da117f1413666b56766432e858355675056b2dec181d638dc10e33f5ad32a38a66d6b0fd0fd6b4ca8d517e5ad770899bf1132fdc51132ce5acd50f717ebb8cd9b36b41aa59992bf8264095284fd3844e8ff2fc34cb108d9fa3fcad16e11346ccf1b302cb2a5b4569ad28c2ccd9a7e6481466da361a68981926e97719e519ee1ee44cbf8de4fcd50bface60c60d1b0ef6b437c778eb3f437c709aa62a8249547)
(br 173
(k 8 17 0x1bf3427dc8599b1675dcc186f8ad3ba1c243c6d8698e118a569aa0df2367f8b5a7e5dc8b9baa0860cfd17742c7087e86b27a59c22e3fd872eee98c391b21e64c9e9c30583fc2ec92a1ec391b1c130a22ec39af2fe51d9375c59cbb98711b43cd30698b398a6f8f317f1468d84ea4a4f81baf78fd504859771776bd7b0b39feb7afa0cf43c9f89f97d2de79816746ce15f4ca99b18233e799253fc18a9f9135ac1fa5f5672268b89e96708dace6644f57d64c2ce7ea7e67cdba8e28e1b759ccaa822826aaf6b4820454a821c93749287bc879bf24ac396f59d7d2f6336bb83fdc167c7146a88d342c1ada32a13e648e5035587336294ad27a788d98728729fa44868492b2e4f97b5f46846f4d986cdd56859b5a575)
(k 9 19 0x43c1aad093d3c4354326518893f5411831c12f63249c9a166c0d0b966ead643d870d32f64f4f10c51833846d8e08b718a5ecad09f8f71c2d99c12f667cdd505851a10c18bbb826e8cdaf6c2b1a0fd192bb94119f355910d997e33c649751c13420c56d45697b2346a99f1026b54119370c6fc18aee9ad141354cf3da2059b30e1e9354d6892902c18775a11aa0d65eccf8c515a3f46a8815047746a8c9b52c3ad6b68c39b53366fcb78655b5195366df8c99b719e205a150410a25ccf0f71e64087f84a8e51fa2fe2044f8d370492bce4cd9307f8f319c678c91024f4f137ebbad22d66cc35ee4af63364bc46c6f8e50b59b67e9c637e5edb317b44c5ecd9b06358c2999187332e08cc99f5b43ccf1913386614c193d5ec9f1850c19fa2d2b6b0e12e60d1b044c8db5ee48e498560d7b75c3325a5bf16967c638e308b93d5ec7992533c33d0f34c25e3dcb68f12f6c1adebe8728df2de0ff5ecb5866cb597b2cc1f736eb397d5ecb59e638cdf0d899b37c971991a25f4774c56943865f4b59bf3cc5ad33226b786fc6f97d05ecd52fa66cdf9be51866c4a88d15a6fcbb9ca44b261672f6c986f0e55ad6f0c5694d31a52de16b1a66f82acb398a3f5931021aa3f5a528c2ce754629e69f992b48bd8bd889097ace12a694ccafe428266cdafe5dc97051ace1c15fcf71934bcdf5a47045f4c1ace6956f3163422f6704d29992ee6dc4cd6f5a56d0db9a52de0a564cb79a54bd6916933e70d6d644dd17b03cc3cdb7326b3af60c98cf1027992f59d770c51ed33e5ec6d1026640f2e097b3d22044a88964cd2afeb499101a127dad1526f8ef1d6628cca2935444aea2d267c1666dc4fccf9b759cc5392d68810fd2ea67ca934ab68be8774e4b825f57b32636eb488112a5d56b50547)
)
)
)
)
(br 146
(br 163
(k 8 16 0xbd97d0d0bc25f5672de6454b0ef57c28c33eaf8978ef26ebba9632252caf9cf34a1fe3f8ef5bc4dcb78d32ce57d335641675dcc196f52c59d7d2be09b8d32963ccc50e2508c934a33272cd68e521abeab2ba838cafa6632491ae205dcb791a7146aa6e2965f8d3734302684f091a36c229ad0708cf18a758f735a9b9421de3ac7e87591b09e8c130cef1a6468d53242d65c4c33122e25dcbd989234a587b9aad28ed86a9462dcbd8468db1827e82fcc918a344728324bf2963dc6791a0950fa274a1714eb1d12ee5c416e8687d166468d28b11e4e348c3f46799f27e34c9197b57d5d0c927e33c698ba93f56c0ae922e18fd1a63ad6f15d1e656d7b0f314657c7e8eb1b69fa462be67cbd96f5f56d)
(br 165
(k 8 21 0xae8ef2de4f4ad9c2105a1edd91b2662b24dce32860519024dc71ad25bc6cd5d3bcc31ee17b286719aa02944694233264ad238cef1d63846a95b2ce1c27b9e6bb8718df8ef0ef38cc31ee1b36fc2eeb49de3dcf35f46d8bb95b2ce0d52fab49ee0e31766fcad8f743c6d57b18aae8e18bfa1e67cb7ab218a574a1a7e9180c3324ef1ad1de3555d10f4f4799390599c23ccf75dcc38c9a6e2ba4dd752fa5ec5dc9bab619f7056f60c3945d8c29d10fb1aa3851b38c648316bf91b59c439b62865ec6985a48797b30abb99730c236cb94330e6d86c453aee214e13bc1b71ecc330e19c4ccdb2365f84b95b1aa3f656d6706aad25397b15b61cdf0df18150c91a7eaf85196f33e50c3ec192758e51f6bb8354f31ca43c7598a26d69031559335750b49ca43c688eb152be983036d6918660cfb57d2f)
(br 161
(k 7 13 0xc51b639470837c8dad26481c2b38bfad25dcf748c69837c37cdb3042d24cc5d912728e10c519a1f6638b786fa36618304a535a6d9e20db11a608c51760c72ac7d8df0a52724f4db3c53f1aa3421dd3441be7da1a3556927a35aba85bcd89cf3863fd692eab888d9b70fe31d593243ba2288d192354d30a719235438c6eccf9675a49c9fe2ec6995948d5f)
(k 9 22 0x1371fe7890d39a694384468618d311aaf87f8e31e6918f134ab681a637d6733e4686bc9191ac1aba1935dc8686995b24664c6a90f0ef0ef43d771eeb486bcb38ff64c6f90f0d986a8e32d2c9a1ebb99f0d357d5d17d11a1bb574619c21ad384fb33e5a431ccf9831a6778d08ef3dc6fade2ee46c26e6bcd297d1f634d9332e46cbf8beade57c64c8dab66381c23cd235bcad860d5b246afb3e17d0f2718f70d795f2b628c605cd334d297d3842ee669de87a72ac8c986fade43c6a86399f3847ba5e0ef08d8f73bc72ad634cb3ad20cd43cb399f2fe9c8c58f33862d2c99830f334d6f09b942734c38d334a0e343c698f15d4ac97d1771e634cb58ff5bc1c687a3625e564b58ff5a55b0a52fa1de38c38cd99b712656d0f30e0f11be61af61ca69ad232229467c4689d5f4aca721fe0ef1be254708d6284c30679867d8d35bd5f0c1169137284cd0d316e304950648cd07199a4082a0e627c142fa8f717e3bccd1c61287187d1de284548b11d63c46092a4686895b1d62c4648fa91a4e827c6991a2841de38c6d8ff5a4bb87b97733ccd057df523456cc399a7088a31a054e51770f730472b5aaea7a0db2ea878d326e2ee3bc142af8bbb226950f1a62ce5b4fb0bb97e16918214c518b7334ef0ef31c7d8709a60cd1442cd910da19a1fe28cc316eb49ca0b3186669c63547b83fc639ad334304e31aa3dc7d051ad218a3bce51aa3dc9d4dd594cc31238cb592f0c48c4ad6798d9a5e5fad212f2d6b49923264bd0f0b89fe9b867c71ad617f67d233663765c5a112336636d8913d2ce48c33c718ef5ac59c5f93d68459c9e8bf62448ccfae22e25ac668ef1be6491a1bf59cb79870cf5ddad0e31ca37c6d9aaae85bcdd9ca32416767c66ad6678d518b36c3c4528db17e3ec4dc1f66d98eb58608d119a2fc6a9be718718b49b63553357d3f)
)
)
)
(br 158
(br 114
(k 9 20 0x13112f1fa62c3ea6e2be624ac97b16e878af96152ca51dd2d621a0ff19e9fa6e43c30d4b58467c5dc5ad3719f31aafa7e1de3856f21eacb2236e12f6447d4f49b36dd612b6e68618d312e0f1abe564b1342624df033c619a233456abe3852f0429627e8568fb0bf1f66f8619de38437c25e56ab221eb09472dc4dc57c8b9472c428c891c27e82142ecd28df1b6af8518df1b6a59f6a194ab482942f6af96b635612b228602f912275bf0d32b24bd931c61f426c5f99a6f8274b13f413a6184e9c256837c8798636c9f8510df6143f456bd20a39fa2dce32261f6a1b7a28617e7e9122be51c37c67b1266d7b0bf384a55a4286384c4ad2e68708312d28e1295613ba04d9be588ad1fa1a2224384449fa1123841295a528334529be28c38cfd15a5fad2c8b8a0e158443cb7ab216e1141b4df16f1c62246985f0fd43c43ccf0cf45c624718bf21e33cff07daf650c6996e5685114b0710d32b251d430db1fec49be13a254b708513a09d30c6d991054fd2c42b42fd670921176fcb39a670ad20775910e25890d5a4b0b9ad68614ad8ff1f659ca39591ad1131623bcbf1f60a39623346d15a699595a45d4df82fc718ef5a45a5a130a618c2b5aa59be0df0feb487d9835bc1f65696e2a485a5e1d617b5dc75abe2deaca72be82c49d1322541c64e44c986568549391623342de2649c8df30cad5f4f1)
(k 9 17 0x234714469c211b25e3cd3f182177564b48f313f16e3cc60baa5748d08792f1e64c485114cd0664cd95d3348d2d60338691c266abae281f67990b2ba718eb304fd03ac7ba8227e5dc758f715ad0aba2ba6f561044a6e504950718f71de1c69b84f8ad9b63bc50a82ae8d100d644a8228478aba0f318e56c89584ac8718ef1b63cd3f254cd07d83ac7d9faae9c24c49fa1aca8605690adade5ac2ee4bace4fc6056935a57cc934a30486b0a07888108a3ba42b2a6690d2faba819265c77ad243c8dab214ea19391430e08c13cc569435a49ca9629627e52ca1bd2b0857c950d22866886fcbb8ef2821de40ad243c689812146dd616942163dc77a1e505950c88d650cb385f8a11cd2ce504e895b3065190097d2ce504eb95b76cc689ca16ccaea2862dc312296799435a4c08c49391e6ad8146879c62fd613042fa584c8ad26882beb48a337c689921a2634af94b3846249c825e2b4538a937d5f32479815a6fab657c60d6f15b3cc15a79a9670b0a0569c22ee324cd97d286bdad22fa2863ac718db1a23356952c1a212f28e5fcdf3856927eacb6a192384669396550d034a312bd99b434bf0d08d0a1ada9927144dcbd989664baad2086992664669755a541037c71b0ab59a13121b31c6758df22e9b8ba8db2d245c64a1e3327054156c33e649992ea46cb798150c1b6664668c91c2615690db21628630c7190b33442cc9152baabe28650438c448951c2ca845c9f9473365dcbf21e654a0a1a5d5613f4a5)
)
(br 182
(br 106
(k 9 19 0x7541eeb49232364ccbd96f51c5a4cf9c92ea4cc286b497f57c04fbd2bd9bb366b488d9332eacd8bfabea3b5a0baad257cbb9916b4ad86d5696259902ee59cca8777559315b5ec4fda531aa099b32257d7100c2bd9170d291a7b879adea38c95a46982ceb7a8e9195f0c98f72deb495f564ad83748bad234caf95b4cc878b095f1ba384638f31c63dca383c8ca95f1777a4d098d244648cd5a5410b088d19c2fc978cd0bf25e3356906ec6488d1b4bf59cad8b4885564f30629e6678dd2be0cd14657ce343c5ec5ed412b2324c39be9fa1a0bf1b68d8f7183051afebd9891b634cb096f48c45c8dabe06fa8e1be6d97746c638ba8db0df61caf89199367c51cc992333d17048c49ace718f10ad97e2ccdb0f11b6afa1e3066cc60ca39773662fd6b3260a6b38e33dd410b4a365d5590db22e57c7b96b4c421e6d8bf8d28cd27c5996b0a0a362fcc490d57c169214bf3f437a345a542ce3058a1613e8d8bf0b32466d9e22be5046d90b1fa28cdf4fd5d)
(k 9 23 0x51c6245ed4137c0d659c59a8e8d96b2b24c45acb490f28248d3f06d870a1e5dc33e2ccf71a62b66f8d0a1eb3aba28248c5dcad9ba6453f25e4c43853315b06f99236d3f2deb08c3a86056c91b3ea0aba46c99833464a82bd96f0bd9b757499b36a38449613229c8b08c48d0a8e4c45dd3f575693f414257cb4a8e19e27caf827cbd99559c66a826f851c9f18e5b84f9825641be4f8ab2463253f1c516e56506a7216e0c337428c1ba28ca137c6091a25e5f9fe1410c31467f9be6789f94148c8785185654325e7f8978599be679f608b9860e2a093f37c14660cdf16e7d85bc9f9be1ba5bcfb50cc90fb22e6882be50d1737cd30518692721412c24697e19e698509f603691a284518e2649be798b11672be2c2ae8678c1ade1e6bda8e15b3cd330379e628c7d9591bea19c228e048892618c11613cc9c97e50c9f89c96275a1a28e22e30c699de0b493956c6998606f5047d8972fa1e6b49622dcdf0ef15231ceb043c6f942619ba0b737c4fd5f16648c8591728e43c3ecb49e627e778a38b737a48ceb0ad9be3ac779a6649fa628fa83acb4b5a1a132a4e4df1d68698a77575)
)
(br 126
(br 161
(k 7 11 0x17b2eeb49231672ee51c51c91ade1bd64c699812de9993927eb08998685ad5a4728728c51aa09b35462a820c51d62e252ad264a8e2d22246a90b1caaf86f8c71de7daea25e22e668c10b8a2e6a8669412e215f5a4608711226aac216957ce50b497f1f63055f5d58d)
(br 159
(k 7 16 0x1924bccd96b1b667c5ac37ce357c5ecb78c38c736c1ca6d8c91e637d6710b1923cd9f5842d67190b4c43cd390b118210a2cc102ca99a2c42c4c136c35a114b115242ce518a1be3ac5ac1be4fb263a6d986da46ca9a519f2cec299215f070d6733eb59b32fe64d2338c17e74c519b627d1b18e1921dc7288d42c6f9aaae82ba64cbfa4656c5fd472be718df0324b49b32decaac22eec28a09852c2ad9e63ad0d)
(br 156
(k 5 11 0xaea1609514a708bf9b6878df2ce57c978654718bba6e57c2dcc52ceae98d50426e6288d34a6557d)
(br 155
(k 8 19 0x648648d519964c71ad20e52b66f8dd0c13bc19f1be5f8b719aca85f8cd114729c22f656cb496b2de62cbb8758ef314ba9920b73263dce32de37c14669a2e6aaba1173366ccc19be4cc918eb43419245c3ac8b9ca315695f41d6a384687b8eb1c62dc8b88bab60e7a4638cd9af664cc5a8e091b76bd987326bb90b65438c63871a1e1ba2ccdf0919693126cd7b30e3b637d6b3dcd50fb21e3bc7590b3155d0b595f2ee45c8599f5758d26618a14a3bcc92161c63dcb49aaba85ecb595b2ea585695f541)
(k 9 25 0xc49b71d65dc59c624d8b6ebd96f5a41ad19236cbf3ac5b864cdf0c497b59cd345c5fcef0d519a2fc649ee0dd1c2324eb1b616230d6f1a60c5b3e6bce796134d170334408b73846d8c96545bcc198b33e5ec2dc5199f5fcb39aa7ba46ae81c634ce52255f0e5050b4a162224568c51426f83bc6faf63dccd0e51420de6284a97b2626a9a60fa1d6628cf96b294c95a5750988d0b6a342b89c501e4c91629796770425d9909f1de6284f8ef131342334b894a2e240b2ab486b56958419f102225990eb1de62ad25bc3acd35d40eb2de5f8dd0dd11a6986f98ab49cabe85ec664d6afe585690e31ff3b667cc9961342b4ace5ac38c5ed690a522485abe0cd1c63dc8d3ea0cf99336d7f2d25c4bd8bd9932466fd8b00f7204b31122fc4d36c6fcd32070ce6e85b8dd254374c99c21475ed9f59c3dc64d47102bb848cbd8e343c51cdf04d9232f642a2eadb2a0e316936c5386d97756d0f2be37c6d4df85ecc59831b68b8f751cad95f67c1ba1babf8bf0e359cf72be37d6b11b2d60a33b6bf9ee4d9aa1ee1a44c45acb3355751171170e642cdf1de3ac6a98aae8c897f33e5ac694449771de33e60d5f5758d0cf8f3af6b38bb8bbb62784c4ac222e51cbd92f312ad8334589b63ec718dd2be51c7b829c24660dbb14671a1e51c264df1ee1ee4d9aa1672be51c3744d9be3dcd521408a354df1f643c7598aae8b49d538a5ed8d43456c2d6384b08b095b315a51932ce4c4b0b6a1921672b63c8cd294b8b2ab48a388118a5ad755f541030662cc390f584bf97764cbd8bb8f31472ee35462ac2ba98d07799f18a3547daeaaf851ad6a08b8ab661533)
)
)
)
)
(br 186
(k 8 15 0x2b252cd28cd96f0d09e28595f15f14634cbda964c470c38d372be5ec648e551c10f19e37c711bc518f117b16e43cc55042dc7894b3dcd5062b9a3940e219e568798df0726690a2be2dc52d43304204488a38e272851cdf1d9342a58a32b262ad232426c5185a4db3b6388698af8794dd59089abe1ca5ba8e08b8f269a860518d359cf321e6283cc6f05b94330438c7914b24410ad20bf51ca36940a32b5172b2132798b11ee648ed8a3644d50272acb2e324bdab60c50dbb62bdad2645470ac9a63ed436541471c4ad0b11b42c4166618c10b4ab24e4cf1472dcdf13916e2c4eb1393cc0a383d1c43cad2083136ad89752cdf324c55f50d)
(br 190
(k 8 17 0xc7564b09390305e1262504ac9e64bc1c21a4978793149b9310ad5645ed39335b514b3124bcac81fe146b09be2f651c5699f3cd4b0df0422c2518cd5041c2a58d99e6ac98a0bb9b3584af959315397540b73ccad8e115b62497851c8796f5fc51d5b0df0df51c51cf34bcc55a437e624979beaf87f861a9633c669894dc5dc7d461cc9b7e66c56d2f52d610bdac256cc48b725e334079a9656d692c22dc5a4ada5e3898aa08bb9411ba9cb4a0978495a4b08aca7266b2a0790d8bea0df504b490f2be1c937c6da5eeaa962966253716136612f705d5564b78584c52b29c8da0c10b083d37c3ccd3314584e152c505370a51c9584dd272d2b0a2de43cc0822eb49be3acbda8e34a65caf8488df1562c45bd5f1b62a52f52c1561c2358e29a61ec3152f52c878b758430a64d7b1d62ce518af87f36628d594e4e5)
(br 114
(k 8 18 0x29619e264a50b71a6315590bfabe314384df99b0e22dca51aa3f2b09895a41fe36c4ca866cc698bf21e1614bc6aab64c49b85dcb797b1ba4dd69246a381f6b7a6e5fc9f86456750cb0ab24e59509f94a012ac494a334698d557d435a4988322b49c51aaa196f5642dd376342169f836d892be0b79862cc71ad22d26e9931a6a39be18e38c5f8db1be2d22d26ea8eb585bcbb93f1bab490f584988b38c9ab21fe9f842cb48e364c6f885a7e51cbd9aa0cfb02a3ac29b83fc38661abe2bebd8a38ff3846b4db1aa6f8c582f6469bec19a55854b08d1aa3742f657d171d648d472625b84fdad32a69459cc99952b660caf96167c5dcad9d62ce4dd7b4e55d)
(br 134
(br 198
(k 6 12 0x19aa193f27214a1f92deb48978f34fcb8ac22869c8b4a82575a516109fabeac9411c2c2845c45cac9ba48d692f603c89134ab497b57d4115f4cc4bd370a19e638caf90f4fcd5)
(br 174
(k 8 13 0x3423fc3ac59cc19467054714717b264d527e19559c2355f0b30cf97e75a8e5643fc46a961d69f851ce31be3dc9886d8df1eea593f3557f1a53822be504b49aa38ac2851a7e1ba113694c50e31be3dc9f9aabf90a1c64fc7b92a19561c306614d51e7342ca8878d33156705b8f759d770c110a1932de5b8e13543125a4a33b65bcc50eb48d4717b08bb3ec19711a52d2a3a961d637c6a8e34fd6104a9ba234568b11a2334da9950cf19f2f66f8498cf16e758b131539)
(k 9 21 0x629f5214564c0999097abea08b893914b27e4e5593927b4504b104d9322960546e9c2504588b4982428e4b4aee88a2ce4bc518d98449bd392c19a133628d4b097a7e6256926e296988978710374c91e4c5162b88628758e31b615f67ce11e458a82066d692ee584e1037c6d284c552c1e66f8e34fd5906ea7e60ca58cbab21d6a08b11829c94a03c9926f8fb2c21667986f9d62b270857c5b9322d2374c51422b4408a09620afad2a59611ba362a09c21fe37437c6da963cc50939304856b457c3361bef49613623cad22c40cfac23b8b895f35ab48de2ee5c57f0b4967342a097128d4b097a829b85dccf9930be798e34fc0993746496952c3cc71a7eac9aa05b9be384691621c23141c61c8611c2568b08a1a829c94a05bd474bc9f8c903354111a3255b3cc1671bcdf1e63ad4314ab49810134a5374648a3a4643cad8709910599be4cc7590f3154102fcc51d679a7eb08c0856d931e651cc531616926e70ade43c3cc87a7eac8b08db1a29c93a09fa5e6f456c9f9e650c66ad24e41691bc9994159c978648ff4fc66ac213f48c9b837581342b489ba72ac87a17b13a648cd03669b9c15645a54328e1db28656466ad2b88a3ac216927466a826f8b49613acc509419276569030eb39be3acc512f312b0a7e25e9b84ea7232e32e9b939565850cd1923744dce093f0d2568990e24e446838428e6f892335692721933cc7590f079a7e66ac21713421c5693924e55931445060443d612b2708519ba26e408b127412328cb78d31baa19b30e30bf28634c9b941384ad0c512421e718db4e4cd2542b64fc9885ecdf1c35bc5ed5b5a451c784c8a8662561197326704a18a1a7eacb7a08a2943c8b78a327e4a83c89527e5c5410a509a164c91592c4cd35595)
)
)
(k 9 21 0x28c5649f94b234c10bba964c49fa36159234b0a721864e4bf8852362284a9370a30eb2d2c4a8e0eb51c9bb66282624b48678c91a2518eb37c1126d85a43fcc5af6a38a38895fcbba823c47d93121e8d89bab23122553f65415a3fc4116b272ac87907fa824fc5b8a5982306312b7a724a81fe8d9371bea08c4a7ecab0a167226b49db0cd1fea08f10b49fe34d4b0c919e9f85484fc519371e44f8a115267867ccf45c2b22485ec8d22e3c84f942584c308316728c61836a2e2a4c937c234b396b0df51c44d370b4a6eac96e0c708d27c5b9fe6087084f9170a3385068b72b246a7262861cc99c53425fc3069197f16e708db1e287864a3631222e5b8c916736cbf91b37c6846d8c18e31263c4648db46c36d7f57c2dc5ed6730e2cd6b0dd30a2fc13660c9f18336c0b731cdd2545f8e35fc1c22dca316b38c6dace7b8cf96b16728260ccf8b10ab1663786289b17e2cca337c6d86f8a319e7185ba260cf3845b8bfaf633617738464b262febdad27b8c998b30670cb7828c34451af67b436d9f3dc3dce30e11bd7f48c46c246cf97b62c5a57f57d470d311721e36c71abe2f6b58f74c435e61ca39c62be898708b722e8790b0cf28e2d25ecb7ad67b8f104f86f166a3833c4fad61ba33cb744c26ca38e33dcdf4dc37caf818e342c9ade858e11ba2d2718b79be3dd3721e2d28dab230651cd28b89835ec5edb30e31be3dd7f0ac8a311a718d30db45c45cb39be8da960598bf31c6789199f5fd0b2360c52cc519be26e59c5dccb96b2ce8d8df08d42ce34fcd5)
)
)
)
)
)
)
)
)
)
)
(br 114
(br 154
(k 6 12 0x19126e7e97d2d64f44dd595bca7850cad27a5f45d4df52c15f1fcc38fb32652d7d057d912b4d08cf2466f5594e4494b58fd0a5bca1931bea79973166a5891a95d4b5afa10f30c5f8d319e31c628df3c55d)
(br 174
(k 8 14 0x21e9e88d28e0dda96da98d1f5132685cd0ab1462649e8ad9231a628e48d4b27a6183a866b5a6d88799e788588a793f296e28589cd235691930699d62b6bda8e2f619e9b90b53c1d4468d30bb8ef26edd98636d4b5f52513733e33c9f8588ad3c459cc394f19e67c9bafa1126e8be87790b3c49f8dd79c30c5b87899e1322fa4dccf64c326a396618924a34b5e0ea6558526256d7b0a7a6e5ec9893d63417f262668b135a42851c678ff16e3495a35a59c15a2e5f54f4a793f62419a374698ef224568c53122e5611370c357cc1a4ab49be0b12becf86e97d26e37c1a630c6da2eb387d18aa39310e69dd35a588b917b1122a4dd4f4fd)
(k 9 20 0xbb912b493f50c9790f5841be1a53f2c2ac9370bd9f69c89f857cb5a7e9b8af9a643ca585ec9794f0668e3644d09231b6a5b5a2b667ca3b2aac853cc18d329616a434588e1565ad34a9c86542288d3342e50d5a5252621590d25a4ad052ca9070962acb22694654d89255a50d0549be2dcdd61449416949497a7e27e9bac20b729e9287092f5844c97b50c989596344bc0274b156537494c4ad258430e4bd6112f38a32256d591b648cc98bb92309e708af8db35a4bd614954b1b331230e4bd6114b25e6255f14b2f6b796b1b33be1772c50d565390eb2463fd475f452c9c95914b1ad2fa9c9592b4668af89ca962bea19612b286aea0529e924a6556950cc297d2b61ad5a485a6e10d53d310b3ad24c54703f98725e2c4bb8eb1c242d7d30a56cca9434e428eaf8fb21656c879375d4fd06e90f64c21e859c60d32fac987daf60ff5dd6f045d7b2de67d392c26e8778df0e33ec6ea7e3c48796956498845cb49ba5640ad13263a7e5a4fb1e2a18b09670b3b5a5acd097d0559be5ac97b122864bc5295a0d359cfd07d2ce6b45cac2b497527ea3844ccf0f136c1b630cfd1c234d670ff14a43c708d343417e374529fa34d3156c2b6ba83e9674e4b48ad9ad18726ec199b28eb0843c499861dea38db49430eb08d99695dd4352d3d)
)
)
(br 154
(k 8 16 0x3f4868db1be21a758c8a620b796236ceb2463c698ada16f35e5fceeaea5b4b3ae21b633c9b8f12fa61448cc497d5b43248596d24a3cd33177326878cd9912be1d63845acbd8fe61c60afa9ca9e0df1431be73cbf85a8fa9c2645391855d4ad6b44e50d09d36a644b790d1e2c6ab22ee3c53d1890baafa4f4f134a4dcb5816aa19255b4be96b1faaf82dceb4cd4702ead29e13042b25d4df1a66484dd251be70a1a1be38c1f65fdad3846d5712b41be9c975326be8ba94324a614c98d0aee9ea96067931324be8e113a0d7afee2989262bd860b1a29e759be1fe38c67856491942708b90598cf37c2ea2fd7d3ac2f633cdf1a653cf13142cc6d93a9289e89e9c21be5c87597f1771825fd4f2be5acc90cfb26be83048ba6e57d473f55d)
(br 146
(br 112
(k 9 18 0x14f0cf57cb5851c7e95b654c68759230d99d32be62c6cd953342d44695a9f83ad7d19a57cbfa96d68be848ca599a5f4698fd15a598c697d2fec59520b532a56b0a2de3964bcc48f68cf57d3f2fa21e4bcc1a9686ac21af286ca852c9b8fa9a134a44aee17b17b6ccd2a7252d230a16144e45694f33dad1a538a10a2d5ad14a3226846d30ade85a8bb842dcd3264e59938236afa17726e2eed69e12faa59434355901c53122a5c157cb38b39c560d5b4e497853cadb0e3ec36c61ccfa461b68d92f1be38d5f057d9134a3edc52ceb5a7e27e27216a37d3f57d4315f32211a34c91952665470cca8e4357d5b41ee3accb97d2f65bcc59672c21d6a393f4dca188d8bbade7d859d7d0d0acebb8b3ade60c51cc1ac2a5a7a3d2664c486693d28e625a114b27a13e62460d992b2468796b41522c9613121863f433467c87ab2469ad0b7246c49421e5f50c1abe0d9afe33d4708698a33479735c501b44a99a3f4628cc95a508b396b28e3dc9e8d097752c30e65d7710f564af9897d48d78464c30cf28685c92b6568b118aa38705372ce43462a9e08d1a12fc6999f2b4588af9473154b5f55d)
(br 120
(k 7 13 0x1951049622b42c995634de94b2fa1de37c2f6778e333e1bd314eb51c27e6f8c71d67f8518cd36c14727ca798a67aba37a3fc6787d13e1fe568cd5d42be678669b63cc28cae95f15f2d475a8e28e624518b12faad89189fabe5a54312314733cbe8669b6a7ada0699863fcad16a1a62ee3bcb5856952618ff0b533c8d0ff16ad6856c718f31fe5686796abe85bc3cd7b32ead8fb6553d)
(k 9 19 0x798fb1ee3ac2c45b9be0b74dc7d9230b515a11a4fd0d1660eb4e49982354b43c6393d28e2e22cd3730c2a45d50d33c5c4368a92ba0fb4dd3d29e50d0b38c50cef0cb9692169e8216e08da5c57d1522664f4be8be9a551cfd1ad10a2d252852962869b60ff16e46828630c6d30a434a110d29c5f94a07d93e7f8cf2960da618bf2b4df3042ba0cf57cc38b15b429e574db1fee0834ab250851cac895285a50bbb8227eb68cf03bc69564b16445a825486b4a57410ad2b5a26e2b44e83cc43942d68deb4a4f5f518d34a2b4d68853f40df2847e89d5742ba5c5c16b4b10b450c7e8a109f95f1825dcac85099e5c5a56b46b4b10698b2644574369421e448cb15b451036b822a49993d0b32c25649eb4a19e0a17046d1524f486b222da5745f877986b48918cf15b1e63bd6903cc6d2b2e090d0b68dad69425888a0e334aad8b0a7e1fe38c77a6e27e5c52313f286b4b2a14733c16c85857467a7e51c9994b2cc42c798fa2bea19c62ba296798c11627b8af8cf1ee3cc858bd95f3fc4dcb737c4fc2ee449692163cc4dcff284564798fa1a6a19de468599431473f45c5c108d15f53c2d5431fa1fab093963436cac87795a2fc5098d167296cc8c692a9e89eaea10d1661663bc7191ab08778bf4f4a9294cd0a5a8e1522cc53c294ac94752c699e62dc6793709f9e657cfb0afa7e2bea185989751cff0fb1a6859be2723cc9f93728e26e50cc30a794342c296294a1ad243cc313f0a52d2a59e66688798e34cef13f0b0a8ea59371fe2dc7d89790d33c6382ba61a8e33cd33acc5)
)
)
(br 126
(k 9 18 0x31a6159b10d0c536266d8564d692be60c0e094a1d57d16b615690375692945ad8536c8595d4c45b44697f2c207798a368cb9675c44aad20eb1e65a4c512a8d8b0b2a08d8f7585691be5f4508758699de2d26f98aae85749895f34cbfaeaa38585850871716145aada2eaa38b697756d3300e0b6a36992384ad9e90c9b6a86afa12f5acd6b0ab49330d799f1beb383ad47216629855743bc8b8e35d5370322529ba2c2c997710b3157d19318a3ad6d30a15f1b648c10d1d5c528c5cada4dd5b4e45a45dcbf85fcd099330a4c58759c0753756b3129bb2a0878ea649cd5d40574c72850b1ba34c7596f4dc3066d86d9c6878c29895a55b075461c5690a6e97559c8696910d2d6ad98b58459c2cecaaba0d796d2c2d29676b4f495d5a5474f45a42d25c4d094a6b5a538a0b095f28e2cb5a2463250d2e23b63742c43ad2f3ec694e2ad228e3bc8b94642cc55b461c28cc90f75dcd99236546945841ba325ad382d2ad26547da7a0d09471b67585ca625855f5d543)
(br 158
(k 9 16 0x5ddd51431973bc788db304d8885059cad7b49c96115b152585a529412a5ac5494250d950beace5acb6961137296548cb9671525b4ee995575751891892eeb095b0b096f6b5592d60ff0d9a1e8d9471b6254a1b1236627ea1ac2ca80a1b4accab256d3915a34a50d89050d8928e774be9776956111b2f6384a38c489fa86b0b2a5284fcbb97f2f659c1d45296756d3904f8c31a6ac9be46c7b55d0c31fe3054b362c29ba0cf139362624dd28e2e4788c927c33e50c61ac22645f58931c3c425ebe9473cc374d9a7250c15b36a6ccdd1e69c8c15642864fa96cc827e5a4e11a6ac9470ff2ee51c7991752c28ea589cab2624b6b321e651c50d4b5d46d1b32ce16f30c52ad6654070a7eb597f2cef68d98cf97b38460a72ac8b3a96c286e8b11d634c3fc788b10fb15a7088a2863c45889b9391f670b2a2862dc2962c8c3272624569c23c43849c8b73348d254b509cafa3da5295d137654295a50a35d42c22a45b96f2ce56cc294a2c427e43ce31be46843ca5b4a75452d755f4c10b08caa862a4a50a31e63357516a6482b4a536258456ca5b4a2b66c5853850d)
(k 9 24 0x4fca38598c3226bf83a8518f68d85f4d68df51c9fb1229638a9f9b50a327e6f8b758418e17b0d63ecdf27c5b9fe60838a2b5c1037b66b0a8e32e19ec48b48c9b368da7e4c59516b2c210f27e8d99326e58426eacad6e289f961655850af98a694c299505babe60cbb8624bbad2798d28c3860cb0b8a59caf917314da9a55f460caf91716e2d56d30a9c80c534abe9855a4f34c40d29922dc898bf314c28529b6b495f1853852f53c36a6f88786d4d9afa6e95f06f4df25ebe9853153956457c31c5aac215f15a67d61614989390e12be38a5846d4af9be38c6e9396155906252319237487ac238a58559272ca86d5692461be4bd5f5b53f0af8be9b519f31a6f8f756539067cdf2de715590cfab29c8f74bd370ac9692c2334568b496136a2845a982528b116938438a5686f85bc649ee3fc18ab49be4fc519ba34c2ee5bcff16e45d23584b89396542bec492f2d266c2d46483bac212f57d91714684b8b6a6956d50c18ad89712b229e754c59673222f6da9a54e480cb48cf8f730ed29c558416965cd98a92be6fa5e0b8a5e3ccc99b15a42be3157f0e29c23146da5eac81ecff1d635a66cdf25e2be3dd59146b0837497ab29cb0aa5857c878a332ae69a51772721e64bc6f8612feed837cb92cf078ed9832fab08335a522425e989672c251a960e31be16e304eb112af8a30a3584caa8639a32427229650ca310a6f98aacaea0e2abe5c54b27e1954fd8905f5c552c5b98532ab085f46496152d755750d)
)
)
)
)
)
)
(br 234
(br 206
(br 173
(br 106
(k 9 22 0x67c322c497152c685456fc6fc67b361bf3ccbd91b60c52cb693521646d5f0af97b2343393519f19f2362c4c52da1624957b1bf4d4f30669253cc599a62262acaf871a46678bd91b30e57cfd057467a363f4869c66e88996928a72834cf33766d848c648d3135184282c997b1cc669e63946e98e1924d457464d692966d85f966332234a08b4b8209f52d5d24a8d9bea382823f58559c9a8b48514aeace3354b266df8a29231e25ecb4b5e14a3243243ccc1a8e4d82265194552c5eca2a82434c5141141514ba9fa17b1972ce26ca352d351752da4d47eabe6f8504fd18a63851c519be5d437c5d9fa57cc99350fd26aa2830e5c4fd50533086a6a57d4b36c14a514a393537ccf1752d285a2e0c888d0e6718f142c6989f22e1a66cccf1972ce6d833d5d12e57c61ccc8514ae9b65c4afbda246cf9fa46c628f15041e2bbab224a24aaf81e55d1ba628bf1b6a5a1e1475ec878e52365d4928798db1694954b4bc57c5a4a595f37c7e8f119e4bc6386259b322494bd8cd8ae97b21a51547051cbf59c2ba3c99ad98bd862b0a4342ba7e89b265a10bf19a0e628c5f9fa6da8217e2cc61ccd99730a314b3ad26485ecc3ad25742ba2b4c513625cb6a8a31cf1059d5d24a564c552cf316713e2da26660c97859946394fd36c57ccf18a87861c648c743c468e516951438c789695750b4fc3946990b1fa37433c2ccbda1659c919c60b3146ae96937d37)
(br 154
(k 7 15 0x19f37c698ef3154718211a568649fa9b9230ae90d314728a509f2b25683c43c5671425e43c57b2fa628e5624072af25d464a8e5dceb4942f25d4bd9425f43bcd30ff33c3065f54719e3bc8b99216717b45cc53c4f352c2faa596d1e22960698c96fccda96628ae9e2798c10569ca7ea8a4cc57c1423c5670e565cff1de29608f29634478b9e7f8cf5dd39)
(br 190
(k 7 17 0x282026dc15057b31498862a666149b9750511af2ce358d30b39972ee3bdc11463acc508b8ef28e74c6d13a2b4609e61a60da4f8798df2165a4ccaf6ba851c51cc3374588858a332428c859c1314fd5145042962969797b1a6624df14b3ac3126f8d33ccc50a565431425e798df2c2a589bab2c2860a661364dcfd1971a63ac798b15d50d27a0cd15a21669aea0c50a46e88d056ad29ea5e6240d336c3bc8b98642d453f4e5)
(br 82
(k 8 16 0x3124e4c1ac21e643c1be36895234324508ef1a243c7895a4e41bd2726297b15a37d8537459ce51a530e5e4fd5141be39a3448786f9e2628fd5157519a15229643cb4a8a1592340f35a4519be6290b1526682d25648d2162a4cd1d609f0ff4dc5f9a937cc50df3446d05a4c52be42c558c926e6f8324c53ac51442d693447893a32a234a28c11927ea4a13f30e48caf8c3a9651d611830df19237585504988584ee9f557cc49bd072a5e19279961655691390b09beafab212f1e652d6915f21e5a5594950d)
(br 70
(k 8 17 0x11b1fa6e8a09624e55d0ec9e91411c63bc7999a2b55d4f40ef4f41faa39a6668ad1ba1ba8692a1230cf1e61463ccb324623ce315f26e564858ca9fe6f8699e266809f284478bf37c34cf1334574b89fa1a6869921fe42c8685990d27a718f11d62ba7e982928624649611a64e4a08a58ff26e296ac93949421a648d31c12c262541272b6822e51ace44ca589ba4aae9be1390f3434df2b21e6498ff16215926e8699e10a34cc93ac25e6f8cf19a0cf192ae89552c918ae8953125b5393c427e52cdf1824e451c7f8a09c11463c48793f2968d84fcdf58460939574dd1de62866cbb95913f3820789692826f8d359cf31472ee9286fa72ae8c195966407ea390f254c514b3223229c8a0ad26e8879793227ea8a0acad242d250ac90d5a52f0369a12b292a72584584fd0d32b24e47e969514e5)
(br 226
(k 8 17 0xc491b0574cd1ba13f574c926e429fa61413728e66af69e8250dd0793250d11b14227eb4a4a514334a290d3941de764e99370f25a4cd1623447288d9ba24a288992545a49b89b99e48c5a4f321613d26e42992264ad0392c49be64c4a8878c946c26ebda721ba324c182b57b654d298505f15a4a9faae87f8c12364e40f31b5c11ba32451c8d93327e4c444b2a19a1dda53f56d01fd3f29664842c549be38ccd0668c3ad26f8eb31418a798eb2ba4a8b68f31d61e6f08c1066a7e52d6913a2646d16d3823249c9953f5250254b0af6564cd2d2614684b49594953d0dd2da5a4ac97916d0da92a8a302089494569455a44c8dd39445)
(br 250
(k 7 15 0x29651d935649c8fd4941fa64b0a2b407b1e63486d334568244448da2b4e51323253d1ba0c94fc9cada0c3ad29f9471372469c8a092309c9875b4cd0c2a7e649753f4312b497528e5647e9ca13f5b4dd09513728e224a08215470c943c9ba463429c9fa5d55d1592d21a626e34cdf314688dd0dd394568758e31b63946e92a1ba37c688e515a1c87293227e4946d8dd1e62b4c9434274788688f1282264954f595)
(k 9 26 0x2c25d40f32545899a0852c46684bdb330256569394649854f4236254dd2825e4ba9691ca5654511b5b419ad28a595928ab48991c11595a4a29921925a56d1591593353d1452727ea4a1390933f49289a5b434d0d1a23947893d0395374943154116d27a788a90fd21e4dcb48c521a5085748518a5a4793343c4689450f13949d1411e24a81289fad213a2a41a643ceb14113a564699be8686189d2467e98a1b64f4f112534417b504b489d2b262a8a13a334789ca17b1d6a391b19e3941e4fd1b66e8798ef12503a45c9f9e31de38c9b92f334588314cd3c4514868fd39468843c5592322e7e9ba4a84fd692720d13c53d282574a28b49ca0f31b65b4b899a7e8ae8334fd36ca29ba428b48a11ba14527a428e533c9190b1693ccad1a42d2134688a93341de38c9299a7e8628d11628689d09fad2514868fd39433cdd07e9ca568421ba4cc684b48c50713749e8d12541ba628d11e24f54510d1fa728250cd18a5b4a28628dd1527e8e52143944884a8c51e4394618952466e95a1c87e8685411424944fd69334514d1091815494e511b2c24bc7e9230919fa6d9ba228688428953345c56d2ba514274335253142541867790b1d6629913f427eb49451fa7286191b19e28a3f4df25e6e8a21411864bc17e7e8cf214a29ba0dd5149290d39499050a8243c3826cce19e93a62822ce9bb421b691aba5b427e9b8c539a61c91b0a146ba9fa0a319f0e643c919faae8a093f1fa8d9ba0710f213ea09be1fa6ea1a06f8b49e6568fd314228dd5144f4ac94723627eb485a5cd5152532595)
)
)
)
)
)
)
)
(br 172
(br 187
(br 182
(k 5 10 0x3cd692ba4e4ba89f8d31ee43cd54341f63bd932364cc0b111ac899a314d2a7251d250c88f14e535)
(br 47
(k 8 26 0xbe87da5e0fb2d252a862faba85f9a50f2234648b728634c42c468f71a6789aa0bf3846189b93329651ca18306a596927250c6398651c5b81ed0f42cef028cb4a96779e63dc6943e26854b272eb842b827099a21e21e46ce31f63dc7999e34a5a4d105f8cf234e50b4a6e3dc8d94728a6a81de12c3094a33ca10d15a45a4d506094a3dc678d51ca468da12a2166a8a38f73444dc9994b2462fce52752504699a16951c9f90f2be4dc57d753555d0928c994303bd931eeb491b495dd2fa66825e2864bd9327eb49390cd69478bba27234cb0afa72a7a1a6030d4b494b493d2c250ce116e34cfb15f27e27ea19c614b3846a8b71a65f4f31ee86832470a96574394688f121a9c89c98235428478aea0ad34c192a58d33bc7b8d550d35)
(k 9 20 0x21e718f71e66a860cc69c21c6608c695d3548d0628c12ba38c8d26a4f4510758f334c4e42152513a4f4ae98d21a306634c2b9a708c1284286a58286cca965743bc9d4949e8296758e1494a2a6a4342967b94521e6a9923942be6a8e524a09a0649dee9a4a5d4a2864d452ea4946750c1c63946aa4a5d53710d4f56908d26e0d5254689852baa28469ca1432344ea6a4f4f10b48f32725d50d0b09ca9eafa3261de59cf38b72ba9f8c68e31e28d8f729607b9172bea593f694bab0625e5d47792351c1e65d4a295d26a14e928d552c3852f27a0ff9bf1a6e08649dea592351c1c6858d52c23bd3f13957dd313f0bab9a09d4d4f152c1ca4348d92525e468a297524a5289793f3556914b24a46c9f95d11b6355f1b32bebe8286384629fe60d4b2ce57c46ca2a2e0bf1fe97a8e0e518a7f8a516e3553f81c3fc3fc79a962963cd1725e0bf704918d351c2465a50b4fcafba6338a29b731a2b4ba89faba1924e50d27a5f58509a8ff18a57cd288b94ea58a2872a7a2be86a7e51c6ccc69b71ee3cc5a46293564d6733c4f4d697d0c8b266947283bd0f5a443d5d2961b535a334ff4cd25073cef4949aaea24a3c4919aa21e1d69290d2ea1d643c86a9697a6ec58728c524a1a20da1457749d15a13ad29ca2ba6288a0a29693843ac9299e34c7895d3141c2325254343c4fb8bf2726444ccb48e316e2746287199e9290d31a7291a24a1332722b4e51c2c89a518226e384c90c53c4ba8788c887911a3c4ff1232963c4f750d350e10f133c8d8d309a925234515910cf434ae9c629633c698e1286798789ca6a87744e9614f4ba82d2469ca3850d5f441)
)
)
(k 9 19 0x1452ea5749aa2e3dc5f44bd9f4dc5c448ccfaea246b6a8e2969f8cf93f28ea180be74cc28beac262cb894a3a291a963041a56bd792da73c37c2c262ceb246cf83cc8daf2585af0e79d677a96a390f1a533e46cb893914b236a3a7e0a39754954b2725849fa6ec18a289ca6a34c21e4e55d27e5147d58531acd832a354f35749a8c99830c566d3948c0ff3064cce116e305251253147192f15d3249aa6e2864d46896d1472da6849aa6646c32ab68e54fc25e43c6ab263dac198b515910bc8d35149e83399f27aa18b898127a275352da788c993327e14514551c9eb264fd2f11725e614a393d46c4cd25051dcf64c9b93321e6fcd3051cb89853cdb36bc61433cc29c234d9b19524a5c46a99b50cb6ad219933ea290d2dabeace1332ea73c4e4c29be4bc8d85f499a6e4f4b69476edb317d12551c8ba9613f5b4ba8c728e45c91a86272304c293d2ba5a48d8b6999296604bea8e30a4fd3762c272878df27e2724fd1b13f50c99ace0bea721c238c77a4a37c6a91b6cc3229295d26a6dd4b07d94710d3958150daf06aa3631c3ed3321e21e9e89eb0a48c434a18e527a9f8729353ad83034ccf51c9f97514b27e3ad0d14b28e234e51372869a93d66d5f)
)
(br 175
(br 158
(k 7 14 0x4bcba8e13349530a0429a22a4508c933418e61d6971525025e588da10a6687d8cf10a56ad226428e62ccd94326261d69306e29ca1772862f6709875a44c8f1162495ad04893925e1f6588991b44e4b492f1a6094228992b452c9d5f40c6bd86092f5a4ae833c2fd776845ecc38d36a42163fccd192b4a4a0c59775a4d49ad574852fa46839478aea5f535)
(br 160
(k 7 13 0x60cb497738a0b49aa2dcbbac20fb60c89a5ec29ad11a2f667c9b9850dd2265a4d505ecbb8cf3558546c234d2a72ae88d88d8e097760cd99aa4e43ac60cb094325e4e48d0c69895a4ae93f3550d5b45ec66aea13f1f64e442c9faba62862aea0cd10b3249baea52838c6f8db75ca19aa13f26e6a98d234fd)
(k 9 20 0xd99610d2969585334345b4fd08d46c9286d8e30d318622628e3ac6f584df0b499f1d661442975584893821b365cb09834bc37e39633db3312cb9af2f66dc19e5286cd9719ed09231b671581071923192878ef5dd250649aa224be92f4c4b8a961b6382355470db1de2fc1eccf1691f633cdf1af19e16e33d2351d250b4b0a51c235250a58c12ee9299a1474947898a0cf28e92b5a19e5dc4b8d99263246d833d7b18e09f1c2bc97b5a5473551b16d18a30a324789aaba838c778df234759fa0db1be6a90d4c55d1af0fd3ac998d983ac869befa8891e20718ef5dc8f1be92a969a819e48d7b0fd2ea75aba5a53702b57973c3acdf0448991be758728c5374e0a1a123334778df21a92a720d52ce4bd69272048cd55a44c8a13223250d5d4296bb92308d94b604ba98925e61c296e98ff25e355771872965dc7f92f62d69177316b8a4a1be3acba9c534a11b2664bd7718748d250e126638c789aa1331bc6a93937437c979ed3f56d0eb1772ce305330ad1aa3943ea5688d0df354729255e43ad7152d3550c584678718df3541f621ca58bf192b092f0304db0e535464ac27eb0a1de3c4728db19e30e1febb8fb0cf16e3fc6d9c618b1b6c48c592e72d2326612352c8d8d51b659c97b662ce714c499119e36d815a42cec597b25e3543ec77aee0c93bc6d8d511a59db35c5250eb06f85888a324cd17119e19e7191a0ee2347d8df1e24e85f8cd18a34464a1a92850c5b9c61c66d8c71be42cd50fb1be3ac678d53741d321662b5a3666a9fab68468648d11b621a2545b8db1fa3c4689c69298508d9fe42cc50b490a27c8690b3546b43b88d0b707189d1fadd9b69281dcfd3543f46e8c54e5235753f)
)
)
(br 174
(br 165
(k 9 20 0x3065042cebb9830d0af6a09613ccb887fb123342ce5dcc18733751b3143026cda1312183314f10ef1372ee275895a464a4a013e6f8d31c2b39e62f60ff235890ff1c28d9ba628284c50685371ee708ef1672ee2ee59ccd049923314e17848d09f9e65dc67867a462463cc678db334f10bc83ccf128ed08d0b0646992929756b42d212648c34c6fa8e12651ccd0d4bb2684c96b52528a0df314568850df6b4dd1140b119f36662c26e33c7b9c23bd7709faf22cd83334b49894941a692a1a2b46e91a5d5f509f8c4895282c285ecdf3144528a27e35a6954716935ac4a4ae28a38df08ba462ccf31ee1660746e8ad33c1471bc5198748c28e28e679c68d93722e3dc2cc1472ccb48a748d171ee79833c55a8e6f843c7ba46071234cf494e10de85ed4759c22c9f8f12ee678788c90c197728d2345cf308992648d0f03ca2e60c9f833ca32364fc79a8e1ba4fc8d9926f98a0b497b18328d172266f848ca39df5eca29ee4d828c67ccf38c798869be070a8e48c6484b9e637478ace0cf28ccf9693351719f1923c489a6e6988b8f70869be48c8b9a66d9aa17b33c508688c90758df1de618b115638467923315251cd192192284789beba851c708c90ff48c678648a93acc53cc28e3dc6f9921e6494f119e69433c38ca38df49433c7b9e6469aa1be38c508ef0b32462464c4c90cf354246649c2798314bb9f5235892b535)
(br 159
(k 9 17 0x19f30e91ada6958b32e64cb8979336504b48858d530e2d266c7d9873ccfb83bc4dc91b5a9281e6679236b4c507e8f361cb499b19b75c4ab2a2161b319c9b9d73f45b9aa1c63cdc933412a355230b6a463ecf335a1e62c442c918b13544ddad32ac9b3e19a3246788528a6b410ac98f31e2515954f5770ff1fa1b63bcca85b90b1aa67c5b4cab86435972ee0869fabc981312c3a1e28a0cd235250cd9e62348d90f1b66a9e20452ee2dc46a4a1fa3ccc51bb03f4c73cc858f69c6bc9a13543cc9cb2a2eec5862d77615230eb1de27230e26c16312a1a6a8354d68da1d66e98a19727d455b54160c1413825a4f32366a86a8b49be928c1a8a11b374ca82da625ad32a6cc588514f160cff03c96628ccf37c48ca099b0f2334ca860cff1413245a54737cf30a38930cb98950478b0a67c5a4cd99e7990f354c508d1392366e8db1c66547f0c49393748d8f30e35046a8c28c51b63cc928d548c6cd372dc1f619a504e33cc324a283352328aca9b617e2c42c20da2554111a919c631c8d8504cf99b30e5f9e637cd53f567)
(br 155
(k 8 20 0x8b85ecc396e03dda15ecc3a466aac25d43b26bc0e373d23684cbaf619ac68c999f61c48ccdaea42cfd0375c934266c719932c2ca8788b397516e719aabb8548cf9aa6941ba3547097e7045898a0a168475a6a1813261bb39e919a10c912a75af633e64c77aeeca8384eb18245d350ef17b3acc500dd316918c15ecb3b3e6bcf71a618a8b8649be6a9fa0e698a305350a08453144a9fa1be1c648d41192123324f7355751a10cf9d63bc71aee0bbbea764d091ac484687798a3f43ac77992d6833e7057b285c50f71926aa4a062b26c09753120ef1d6c98d55dc5dcba91361d6151c334868dd1a1177624c530a5d4235674e4234166a08f103b22dceb1666490b3f49c90aca9852ea0678e1038b266cc5fbeabb91a1a1325ad4940b73ac6f8c11c27e89d4d53d)
(k 9 22 0x61467b42cd8878ff1c63cc92ad20cd987374494f168461d0c8ce32ac2b060ff1ad32a6f98a0b49a1314df624324451611613758519530a4a8e486e9832dc6d99f0709c61f51468b9be3dc45c6db3e1a12eebd99eb09aa183067961654a33144a9f51af33e34ccb8378db37c638468973dc679aa798234b30df33c37c708d311a3dccf8cf355450bb9b3314b68cd5d406e99234c3266ec0e4286f8f324643cc512aca80d548ce318336d0f0bdb426f8ce06a8c548c45cdd32464cdb1becf9faa08d68dd17b3066b5413ea9c8d799b19b19b4e4f14d43363c46149716633d9535a21ea28b4a4a30243ccd8f14d53d0bb96d3267e86245b8df166435950e78df33e28d832ee6a86698ab08584eb0699fa64c8d9613744e80c2648b3142224dd3341a112e649fa2753d1a132a7642f66f8c191346cdd08a236d6825d953f4c516d2e2e28c19ad1fada9a508918a27a598518698f7136314719fa18a8d9ba4a83acfd5d460c6a43744bb2a6b4fd18337a5dd6d5141613dc7183dcfd2c24c84d91b324dd09b35e46cbd9663365b43cd7b33cd55042f2dd8c0b165dcb38c59cd2821c13765057b3a62f6c18bd9712eac597e0369aae09890a3326e1acecf87999333c30ecf98305ec699e6494cf0c9b86cf8f759c2ee33d93306b0b9e35267c7b8c9af22ea49581092b2667d8318336ebb8bbb0e695af48c39e3dd67031c6a8cf1eebb9952e2605931d670c0648d3514ca98a705671ee33436633dcf17e6a93d5ec1456b56d326c39e60d69953746aace36c8993d46c65435a354c71de3ac9e86a9ee46d7730eb0ad24d547)
)
)
)
(br 176
(k 9 23 0x10b1e61e6b38db05eccfacec48314979674fd773064e40e494acfb06a584ccd9ace2eec181eec1977326c38fb1fe24664cc583ddd35dd6950c0dd60c6a8a317761d933b62fcc8812f1ee37c53b76c3a860bb8f76ecf2a86395932ce5e4c49b35a547193177246a186898162464cc09696cd3f087aee9cb2a1aa5a45ed413661aa505836350d03dd934cc67d670bb98abd8cf985037479a7261cb498a2d2caace8684dca530219a3158706e94a3165dda5312868c9ad2a38b398733e33e4bc66b6630e3dc878c5a8e4bda51b114125e2ce685b31b58552c4cc1a5384bd9be18a978d352c7e9cabe8a38342bb94750cbd94b5a44c9911470df0ad1c4d53241be648e528ebe89b91b0bb8718ef294950df3142a4c9071a1e3cc6f8c91226aa821463ec3bc7da6648d433f5750c1a8219f5dca38c9b0eca899afa0cd11725ea1810a66ad24bcc1a8e0fb37c758f31929f98a868b494110aba89186457728651d710625872f63dd430d2a8e9990f066a4633c334c997b3cc6fa7e869aab686684793733e2a46091a1671f64dd3f1434e59504a99a3046497d5d42ee2284889d28ebe8993953d)
(br 165
(k 9 23 0x3147f8ad0dd0cb9be5dc568f33152f0913941fe3c47788b8f71991a27f8c9374186519b315a728d550c679470568a31ca3545f8f35dd911b30a50950e31e6519314026a8e55dc1ca355a13c57928225e5ed7d0cb9bf4bc7988b8ef1f70c92fa7d8618973ac7ba5e1de79903a86bbb16a28868314a2b2e4dc72afa6258507f9ca5f48da7a05288d4bd971974fcbd9370e306a8ce798f706f4c30c948c4dd0d3ac678d518b1926249f9e6628344728f33ac7d8f750c36650cc30e3192799debba4a1c239433c7d8f7286b49471cf0e306fcc33fc6a8f750c6fc8b8f71fe7987ba4a24a67aee1e664c679250e108d24a728322708f1286119aa326d0aee16925446c3cc9c94328c1c2878f7494508c95dddd037b6650ca3b36bca8a0a50da2b46a9ba3c492b0a0f75a4c2a1a0e13babb89d28a04522ea193928e729854f40c98cf685793cc33c0e35e4ff1eea18728e14e5770f31b37845099126ecd8bb8513b219119ed083fd431aabb946a2a6a11a33c5eccc9aa061897434708453cd852866449ea821b63fc114728c55149e848c4c9e328d35033e708d35149c98a4f434c9aa1a18a669e606795a32e3bebda72d08d9b0a1b36fd6937c386628d332e67c9ea36be8cf9a10cf8a916264438c6aaee468a14d42f69c8df5f46858130a07b92a614679e621e3dd231b6b48dd282c4ace0f328e3250d0e50cd494a29ad11437a519db09b99334c6290f5dc669aa005334a528228a29462afa3760cd15aee99248c7f86694a3666d426e62b62beb161372b4868314878cf35428464a6a2d22846498526e8683dc79a4a354cd0a11923c53d5dc0bf3cc718f726ed7838cf3145354cf1453526f4dd869b6665cdf1b33fd472822ee4dc22e6eccf1353dc9b84f5b330218ab49beef90f5f5675d4c18799430ad2ea27487851977324d50d50a2688678f3246628598251a1274f11235f571)
(br 179
(br 161
(k 6 15 0x10d066c7b99381cf6870d7b2ea64a1a4f56923606a95a30cf11a67846e8c18ce70c2eec8b5e16d3263246eb06655870670cd9fec98bdb6e654375ed5a41fe3ccba9e95dcc3b3ea2923)
(k 9 24 0x32a3844bc798d512f37430c718df2fc91af62f617b37d892ea254f74348d92518721e64c3ccc99467046dcba9b12f21a13f4b68dd2f2c88e4b5e03fcfb21e65c671a63cc71b262f638225c4492564c494bb33d695dc3da326bd96d644648dd0d0b36c2b0640666c375b73da3da8d8e78e535e0ff5dc679ba3259351c1a6618c919915a52861c899b37052f14633e1f6e48c107988a448c38c31be1ed11a6e94a305c11467e85edc917b33e5188984026e9be3ed7b7046883eccf9be67851c8b9be6983ec3989f1a66f9e61e62ece13142b445c25d0f3f40c2b8228dd719ebda5e72afa12f1e662833cbd9ca5e4c1867c629aa38c95152468d308d0c8a5e72afa35ab6837cca8cdb665f4c507d8df1341accf5ecdd3c54507b4c29b6c183f46d9af322e49931e68b8f7072a8a1bab4a8e998342678fd2ee18a06f146599be67c7b8cf2ee7d8648c98c9b3e19cfd19e878b699114a78a8a48d350a324644c7b9334dc66c234f10cd983614dd08d35a5b47e8dd6446bcd999133e5d432237c644a53746888b8ff33e7291218b6dcdd8678f33141f6bd9333946994619f234569e2bea722d207088a15abe8f1394468c29faa29354f45a433cf321e644c399319b30a366b4aee3222da788c91ba336c2b0617b3cc5ed451ca4f40d511a314c0ada79a46a3a7e0db1c69f97d33264c67cbb8c55d437c327039e67b4354cf0369be272708f15f41c23826f97d272368a38db35454ada064e075a4be8a930a6f99f0c52da43c7b8b71c26a8db27408abe8618c70c333c3ecdb22e44d2f0b718a5b472ca395233e9c9be0b72da6f8db354dd1ad2ee2a440e628a50dd7b45ecd9b3ebe8518895d4fd5141ba10a3153f5ecc4835a79af66245dc6f4f3312caad2266bea1a4f541)
)
(k 8 18 0x5046a8355751134bd9b06f8f73225d4f787ba5e0f71e666b5eca837c9794eb6a860cbaea2fceb9be6cc6253f021997366da8ff4bc3cc45c4dd912ea26e7b9be2fc5d4a19fe16d6d410a5f8d9a6e7f8cf1ee97b6e2ea1431e63ac64b5a25e334d50d5402ba97d5b45b5b37fd7b04bd6d5f5a512f2ea0f735a5d497a861aa3cc97a0b3e276d7b654899b364c4bc6e8c10850cd3266a97519e798d687099a5d4e31d612a2fc679eebba1a0d515a3246ccdd5ec35a6849786b5bb61c224978f36dd7b17b65c6ddb337c1a2b69337b45d44d8d325c2fa1ba33def32a519c164c1a2be9c51aa6cda50dd12e0eb4bc354c8aeac982fc6e8d119e97867b22d2aeea28384ba92a2fa4bc64c971a650ce512f5153d)
)
)
)
)
)
)
)
(br 154
(k 8 17 0xe11e65f43056d53c714ba8bb9671c236d4357c2865689d1e65d5594cc3ac48cdb17d18219e634708db1fa5f55f0eb182644afadaa78385af31a434cd9a5322aca7207ba7a33d252ea0fb18a33d25272bb9891750f19ca645395f426237c6795a272868868df5d45d57d57c1e6bca9e10d7149c92515a4dc24ad6aee2be62d751252725d5bd5642eabeae2a5861c6095a187182568c91e251dc50c996733e3cc16709a274df3c450b5228eb698ac4804f9b37d4c9ab2709422643c8b90df0d319e43c7591a1f67098a30e4e811a27c608b137c6789d3149e9e29284de092fa1341cc1ccdf3c40a337cc92fa38cad5d41233cde10ca30470809af286564cbaafa1372cc608eb0c99d6305472be714c93f55d)
(br 146
(br 82
(k 6 13 0xef1c2ac8709694345a89d1fa5c478828eb0959286272664acb7a794cd09c9592d266a1a147584fd654564b8b6a0c537a668fd5d412a57c788df983366e08713123056918b3066ccc49955858d)
(br 202
(k 6 13 0x1ca7f8b119eb48db56c6cc43c9fab69e81d634a72a6e36c698bda46ada7239a694c893d2b646d472e250c48c9793d27221659c70a6e51d59)
(br 226
(k 7 22 0x57444879162668e51b4574bc9a53222d4fd21a1fa3949904c9422d47895a1472b2ae89b9a15a41e26286511e2be1232964dc678daae84d9235a47f9a11ad564a39420ef284d28f1304574679712a460cb8972668951ca15d1c92ba2baacbea644a116d31ab48991e2568788b499a2d2c68478df15d0a266962264584e52745b4b895d3f445)
(br 34
(k 8 18 0x33e634f131228e3c4c4b42ae9390bb98359c6855b2c29e816262b122be6fcc49e2b683427a5af6346853d2dab485a4e8b1a5b5910c88a39392a46a5893325c56d2d236660cb496d1696853d2b206092317234db30eb1fa5c5af64c334608f167c306265af070a9651c33c85b26bc86fa7a7f5a12c26255d1cafa828e142ae9612b2368af8cf3044abc228e8749c95917728e2beb69392c2565e13349e8c68851723142f25b45e55d384574cd0df304574aca7a5095a27a51cfd0af8708df575e1057d231fe51cac91a7b4cd1e472848ccd1fa51c334a7947584b894b2725647293d6942340dab0867ada564cd03a4f47e89e9cac88c887d8cf57c34c798ff27e33c26e4fcdd91a668ad5743953d3c5ad)
(k 9 25 0xc31a633c27e48cdb15f18a34ccf0f26688686d30412a268c103a4f4429e23942ba5b4cd18a25427a224369ca5a8af8fd1cac88669231e4608ae93d3c4b109188910a2c4b882c99e314584b8b4a2e4cd03a0f13349516a0ef3346d1ca1ca9e84f4ae9627e8a21822be3ecfd1ca4c906860ccfab27441592bef08f11c2a594727e193306cb8cfab6e68bba7a7f5a109b9230f152d772e257da91b33a26a4cbb765840c52e4708709677846d1e25a5891d115b2e2d48d4b12316734ad9a91832b66a4e698b4f4304ad9cd352a394f312d0c4aae864497a86342a786253f5749c865d774f46ccc4ac2c6850cb72464347298d3125e47e8da991312b08c1ae229e6844aab2d28b383050d2d25758328e25e42c57cdf9cd8957106d2d2c4ada1891891de27cdfb3e64cc88a38ada72624a9332246b8ada191584fd2b215b1f6564a194b5dc38c69ad221e3c4b09475b53d060cb8b26d7866833ce12145c8d36cc60c60cc9b7e37e609b32e27b59f18b1bf35ea78d7ab62be1591266689d0d22e54b26e4fd791591975dd3d3fa0fd2b653daf1473eecbbe2d085cb125855d1cafa8af81c257c6f8ef3fc798af96e9f8a7a46266c1891a9608f1a6718df13f3bc60a8eb08679232f65dc0eab25c41c23bc6f8cf4fcb0891a9e2be48d470678e107fabe3ec6d4fcc55b4584b8b1a39a1c2304952b421464cf88bb84d89328f018a594733de10b31231c22c8cf734cd0ac942224699621e637c7f9721de33c758df1f66083cc678ff2be9f8b72b253c57c778eb51c64c57d8b29e9b8a78a3b26624f88c49e339ee6b42304c50d331221e4992317b1a65b4c998951c312a3a6e10f1d64fa7e78aba2ba2c250c5b8ff28e5b4ac96a9e8918e12866ccd084dd5d4f4335473f41be3aca196729e609a11fa868e56b48d)
)
)
)
)
(br 126
(k 8 22 0xaf977694628bba162be3363fa72be86dab616abc89cb0aa785a87d9172162fa664e11b648d4f30ab697117746c0eb4e4afa9e5c487a5e17d46d31086831472afab095b53cb3a6e5d43ec22eba9391175b46f92f57c9185292353d430654d2b5e59cc5851aea25472ac22eab88b098923616aaf9232eab6a8e024d0b0bab066d8779928788ba36ad9474f42dc0c91d41d57d12a26e374c528ce088d0c93ca37462862b8265d9551c9898515b051d3730eb3b260892156103a9927357536a3365d5854f55d)
(br 114
(k 8 15 0x7f92f0894fcadac25e45a5592624dc9c857cb398725eb09890dd322296af8a5ac21b334c5b8c52beaca72be8b489797732a565616145a4388c992f27eb0b1a19710a2b458ad227ead94b2b20b52fabb864434c5bace695372faac82b2bb9671d55b4e40a5a867f8859be2dc978db1d414b264708db6b4450bb93f25e3aa8e34a0ea9b90f564384548b913219f2ce3d95b272a5afab0a7a3065642c5cd1612b65657d0eb64425e12660d3956ca1864d7d322b09474f575)
(k 9 24 0x9f98958498859d3f28e0b69c11a59b1921863848b8ff0e0af63854714753c29659ce119e53d3f62428ec594f3266545dd3f5851b31427e4c49b9fe608b097b26227e29628c89827d4b1467f8509862dd8919217b35a5193f3122a5610ff304c537c30628e43dd130e6a5616d47149f9772c2655850ff0c11c63746da1e2c2306584714d69cd57d7d2b60ddb3660c8bafa43c33d5f34a36d6d30a0529f6798b48df17e6d8d09c2978c48312529826c57d30a9884e5a530a16a3dc628cd1a6798799c299a9e0529be4e54f4dc272af96715f2ceb087d94f19f3662fc97abec282cec4ac213756d396544bc9c89c8df25eaf86b4d9b0e7143a8d6ad248d8930ab6a7e34a2d469422e625871171febb92f2463a662497a7ecaac24c49c819a4e4a56955f0dd1921921d6af9c33365a4c536a11a584e2b4ab6a8638a0f367d6117b64c286b395b2f6ca8644a50e2322b085896ac68699372be70416a334798d35f4c530a9c8ca8c91c2b4ab2137191715591594e425eafac21e615ad88c88a536a59d390c9b3e2be4bd873223dcb3ac2be94352c17d71460860c5f8cd9e69fb12629851a916933ec48bea966156157416a1dc38c6f9523a96d1465641e63fceb0b9146146618b737cc50564c5654d682966f98abe8b6b22348c104c54b37c6d8b5325754346c4286214cd5a4bb93906e9435dd611613162155921a0a39826c4be977156b48c89a52b63661693ccd28b75dca3a7e0b74fd0d58413f324eb19a09551cac8ad3852f1870dd304d880c99b35a5ad6d5772b260d6150c326c197d2ee56c2cebe983286b0a962b250cb694b2b608797d59d592862faa596d6d5392d456cbe9430fb2fa1672864a90d4fc3743748557561050d775842d469ab69cb2a2b62d46d4c8aee6842a4b68b51d432459c54943335950cd152be8ca9a114b5f50d5d40b3bda1c29cab2272a596a07f9af59c5ba726e9956153d)
)
)
)
)
)
(br 241
(br 206
(br 154
(br 165
(k 9 20 0xef1c233d7f1469c9251c12f63245f8c4b7e0c91d66c5bf3065ecc49e617e6a8bd97f2ee92a8e1772fa3bd472fedb877ade30635eba9892e25ec4cca2ade5dd170c996f37c64cb7a4a9b87b867d852f6394df0e50e5182366adafa66c5f57717d6143946088d142c48bba869e84353736637cd086ccdf5f46849b9912841f4f10c89b166cbe97721e64aea3365dc3441233cc6f94625c37c8d1f6d893a3c24cc5f4cd9a16c5ed1ed13a13abbb02125146f093319160437d7d39419b0ec92b666a5755e45d4648f10890c9a2e5193319e3dcf30c98c2b3e2b6cd9466f899a86b885bd7d19b37e5dcba9850c52723946490f1bebe9462241bebe9e2a2ace1be3541febb96736ea183548bae2394ba93d3c437c9cb822fa1de3fd4322419f21ebb8e112e7783d99e59c6f9474955f19130a5d4bf830d390e51a2568779c2324314c10c3156928d55dc1a2694778f1192394708389a53557743c6f8274d28df4e41cabba860ee28cf345c192435752e20ff344608c917f28a4cc469aabb9171f537a684a29771d6b79ee0ab1c6355770c327ccd8df1fe45d375642cecf8c19af56c758718db1ee564648f10a399e4dc7b93137d7f06498a3943c456af625c9885ec9190f1e43dcc90df1ee789aa3ad750e58933542346495a608688e31aa324708f7068468aee8799e70cbd8c12b634a3244e86a9ee9183254721e3dc3c4708c919e9b9d692817f76c354c934a4957b0eb385470d50f15ec928eb3dc5ece199f45c5ec7d5a117b3ea3a256c4e9e2c486a8c566d673cd5d)
(k 9 18 0xbaafe37c59c4e9752ba788bfa461e237c708fb1fe3dc384718c111335427cf731c386c99461a657cbf8f7085b265fc69ade2b41c63dcd5304614df022e419ad64d6f316bab3e0bb88d48c394c35bc6f95b2be758316929755dcb598118287814a214e12b44e90d0e11be628af8e53c462c2de5b97f57c99899ab6e68638eb22e57c7d87290d06f95ac69a23c5910ba9cad2a72ac867cc1977332ba8709671a208918242cfd0c92b5371ca0e512a305373367886f8788c924ad4abeae85dcb7a6e1e2c898930a2ee44c799315f4afab62ba3ac1d638458a4a574574ad15d395370ad3047d8f31e2ac8688c91fa1914955f0e55650f4f47040e51b63e860d5d235170f33fc136ae88d3dc0f7355592dac88c8b4a2ce16737c7798abe9e2191031d9b2ccbe9855ec2ccbe99b37c678c28cf3dd672665dcfb06145699f3556b272336bf83c4f0991354274f09914e4614649c13f56719b19b34a2256b0a31e29caba87a8a17731660ccb9d61e27b8b59af1835dc9e99718337d6f2f603446396d3fd773ed330395592d6c68cdada2ce7d9a55154303f4eb0eb0eb22e37c679a644c649c124ab78928a14cd5f0df24a1be4947e8e11eeb396b0d51c234c7283dcd51522c4568c51e43dc1ee37c3c9aa394f293d6948d0c10e13f49289d113314a10619be0bf3f4eb0d33bc2ccf73255d4dd47)
)
(br 162
(br 165
(k 9 21 0x2861432ec5fba633c8d86a8cf3ccc1879983286b78978679c23048d8c99690e146c608679e6628708be98a38ce502b261b32ee85a4dd1c2508182ee9ba294e32dea19fe34a4e44f84f895146564728d52ba2ba8848738433cae952878c28718d31c10f31f4870d10ee56ab202f887564c31c27287f8c9574ef0d513e3cc11acc9cb2de2fa0a1254eb08d13a2b4a50c308e6798a39417c5f96f15b3168d9ba0f36cc6e9aa7087f8c30dd38c23c519930e533c6fa5e3542fa628893827992517d37a5dc44aea0f35fd5b1331e6b7af616f6bc4948d97e2366f9a60a35fc34cf30f33042343e8812ba2744da4a1311cd102929863fce53bd470e0b6635437c9f10f4e43225f8df32633ec59a61fe3ccef034a6e8d138c529fe1923fc79a5e354b7a864b85583944c48730c648928e33ccef1af0ee6781dc5f8f319ee985f4f319eb7a5e143314ff0df9d62fc1fea198646c7d8b48e52f2718f30f333cae95b2de354670eb1ca374718ff02952515a3746a91b2fce11790bf56cb79522de6f4fb8cdaf656cc50e16bc2ba205252ea56cef51c142494b7a8618a324799de51c976dc2b4688e119e2f2469ad18b2f26b55d12f2721695dd433949e850c774499a6294878cf30abb97b28e60c5a56f17756c5dd5d37468443d7730656ca396f1b66aa2e185102bb86a92525eb48b49365d4494c19135bc5fc35440aee2fec196f50c384ef1250679aa375771deae9ee1411be1bebea721fe22e336628728eb99f1eebfa8e28ebe9be11728e66cdf2ee79817e5dd472b63c4679e638c7b9aa0bf51c7ba4abd83d8a519e15a5f45dca39171fe8d9ba1864e4879ca21e6a8618bea363cc890aebc26449e9850bb8f32fc468a118abea4a7085bca0b3637437492a8e5dc1baa397745cd30789fe354204f750d67)
(br 174
(br 160
(k 8 16 0x7590b1ee0892161a6508a9192428224450da5685a48916622e85977254e10698208b328c9f85a5d71a64a91a31a4fc5fcc695b3824fdc511456c3828b8f73f48d93f654dd1471c267cc288db061a151c8daf628e3857f17b33e46d7702fcf328c6e8a39c28b833cc18b73846da1e0dd2f6bf99733e43c678c296b16e25c67ace2f660d473dc43c26cf73c40d633cf76345b53f3545ec384678d323651870ad61831c2519be2b433ea38cf23644c51c64a2e43cd50d522e7890b06f8f159c4a8e16b45ec33e19cdf0f33fc87ace2ce7890b6541beb3a724fcc5)
(k 9 21 0x5649cb2a6b4c50bc9593fcbb8c1a2e5ace516f2f619236d173549f85acd53dc59c5b8810f75aca3a1509b326067ace6ed7b12a4fda1028c69a8e324f322e3dd770a3a262267b99f5ac4fccb90b1c21a665d471973dd593542f6bf91727e5bcc998506aaf664c8993d2d6d0836634ccbaf64fc8d9cb1e7342c9ace37e5fcb6b3e1fa9eaee1bf5fcd085ac69b2ebb90b5660d0c59b717e6bd171fe1ee5bc89afe4fc5ece09af1062f6cd89eb4264c6989faf2a381bae09c242d597144fccf81e6648ff59c3ccb59ee3c49faee31665cb7ab2ca83dc6489f19b17f3ae67cbf1e71aae08895eccb8d0b261be67ce088934d4732ad6ad213f3541ee4fcd57143545fcc998b3823a651c5fdbf3826aad62fe19f5fcf727abb862cd556406e8f11a6f885ab5959262e2ad2d286a8564614caad2634d499b65cd783dccba262da719c35fc0c9b4265cdd1e2634ac9aa65465cbfb5eb3ad61a567c989933860c6b5ed099959d83059d85316b58b396d332c1833c895fd3f19719559c44d7f1af3324e4b697f60d5b1690719aaac8354d9b2667d67061ad61a52d2b5b3e22ee79392fc2d24f88917e9f8e09a11aaad873ccb93f5a4e0b2abba1e35219b43cbdafe33e7b83f4c319566c19c408c119ed696959c564e09a12ce3cce699b0b399f1e6b4b2abb866cacace6dccb8ac99b32a5a5774fcfb)
)
(br 172
(k 8 20 0x5bcdb93f0dd3dc37a628d53ca10b1d6debe274c6d8f31ee384d08c28979951aa2de7bb2e16f1fe394df18e2fe7598a17616720c55a5e7082ac4bb6e19b7b4db8ab5fcca98b50cdd067d7f1b7614c58c59952eeb79c2316615a52165f83946886f8c734a42c9f314a186a9ee7885bc5acdd45ca39a6b4837c3cc8d9aa6942546a8d1374649c233e5dcc59a550c45d0b17722e374d30374c31aa42c648d323456cb7b4a78b221c511a6e8bb8c71a642d930e55d44fc66c27ea18e15fc384c9b16b396b0c298b374b39ee12f64c7baeeb4850c69869bda67d671935dd910cf899aee18a9f9833749e925694fb1851c206116e45ce1b2634a5d8f10cb90a34a4bcbb1e2c2ad636665c779c91e2bf89c83557732e708ef56c5ac858ef4fc39425e6a8e524a4e4e159d0f0708591a6344c50f71c27a4dd1ca0dd1be384c50dd12518a2746e9c21ba7b82a2decab822ce664136cc96f70456d0b6457d)
(br 173
(k 8 13 0x28bae1ad1b1fa33c2fc8996f1fe6f86f94632e25c3fcbdace45c9f83ccbca7e0db97e6f9a55ec382cd97d2f6c98be9a13364fcc951d690b7b2e5ecc18cb96d2de1febdace0f324abdaee1695bcb39833225dc60d7b45c778c29694fcf109fb0a45cb387eaea5b465c614d79175d49f96713f5b583075c4fbfe3859718336666d675f445c6784f4ba99e3fce30c2b9e684c896d60c644d2a66bba1e0d0b82b39133321c22b436844d1b2d62947093937415ab38879173844d9aac299102a467ace2ee6a9c5366bd983102b6844d1b1465dcbf9670a3216224709fa0bb384c55f541)
(br 179
(k 9 17 0x2f227e2a4c9362394c69930e50a530a3943cc7b9aa5688d1ad5b49e9e23ba3c47049c82a49c8df1e2bdb423423dcd532ac29b13741fe3ba4498d3423426559b37434266d973c43947e8d35d41aa688a935ab6a1e072b265b5831935dc1ca7fb3e33c286685791ad5b4f1177306878a397733e6eb2212a6145ec5189717662c8d9933ec5bcbf21e0cf314c89e219524af38e30cf8c92f2d987ba865d8a312e3d23941b57a4dd1ca4492510f26610f79db7336e0b261aa31481ccf9bb1a24a8810d514a728db997654f15dc326bf97b1462de7a44bccf66c3dd770bd88133e6f83dad99fa3149706b4f31febd99b5bcbf0cf9ef35e705930e0b2666d6f34c35a798cf88128cc951d690d313f3244e8e10d0b927b42346aaf6162b484fcc91693144e8ad6b46d20735a3766b59f254408a917b02c4cf102c9aeecc8ecb2a17b354549ad6443845686d0e115a7047b8bda7e3c4d51950bd8e14bc6a5392541326abca6eb0a0f115a4e4c51fa225755045acd99793221a128234dbb33667cd983fc79b92774f0b6ebd87a4b10f2b48bd9af3066fd6f0df23651c878b4a4a1c21c4891e218636e6ece1af65b417b725bb07098a394df704152729120e53ec87a4a18a1bab69e23586cdb716946c5a4df1c94cc50428c8d8cf0cf3cd2f1c93425a5df5edd70898f3236314df21e698619c126644cb482d8f70c544c799e21e669ade0a84bd0f18a46c99875db70704df6dc78ad20df705e15ec704374d0bc2b78ee9bf3821b31ac628a36dc77539666150e50da34c2a45b8cf2b424a2ec548f15ec9c98a1251666f8e31b62a4448b78df394fd5d57d)
(k 7 15 0x4bc7b85fcd51e425d91050af65ac719bf19b37e1c67b5b35fc6fc99aee27abe97e36e1626b4df3263744ba8227a36c8999134c08a6d44089538409f644469dd2fa1a44514a0a5644d10d2afe4a9ba1be2fc4b84c51734ce522422638c850688dd3acdf05adf70eb1becb99211365cdd20c0ff66cdf16c354708f31c61c33ac7b99f1e638cdf2fc66cc98bd9be6994611b26666d7719b37cb59b72de5e43fc798e327a25e6f85f8dd3364cd6f5ed3f)
)
)
)
)
)
(br 146
(br 163
(k 9 22 0x4dc1e6bd9f51772febe837c8d35a7d4be8c959c59d752de34d4b2be05dc3ac46a46708ef64c6fc648d3316d297d37660cafade37a3544f8759231921830c530c664c93ac8d8e31ee46814a75b82be8cd3845e4394e0aeed984f8d998613a648db3bc5bcd30df57c5e41a6dbb4a1e6d995f67d4b01c2758b75dcba875ade25d371af3061c2bb97e59c6995f4cd590698df1c63dc6aa6e2b6af9235c45bcbd8eb1933dc3544fc1aac58b33dcad8b78d50d53dd370bfa6e56cc196f2fc8d07934dcd0708cf18a758f70668c317b18a30c8d19e1e5124eb384d68c49b69186683ad23314d305fc8d3846295b734a10519be18a274eb0c99773acef0344c50fa274eb1c236d231aa6481c2ac93d1ee3543dcc4870ab29191a0e0ab236cb8a463c8ac9891aa60c9717b18256c6a89f8f720d5ecada465f8384eb16e33c7b94218b2f64f48d2d6698c90b88d5312918ad8ac98948cbf09199a4f4d3189285c569460c7083cc9191a2858917f306779b30708d319e21a384798cf34a628c1192468694c513a395c53ac1c2564bcb4a34ae28d335a2fe7d4ec8354512f2d284a942c4817e758cf5dc6fb66cf83253707994232491b9e1936b57f33e17967da55ed4b13f1a62f631c5b9372fe91abeae8648d30234e31b69f85dd5d3ac1a52fd5d5ecba8cf8eb3166fca1ade918af9235f56d)
(br 165
(k 8 16 0x1233262be9f96f1de36c798e98a92f615267867ade57c30c6482d26a9bb57cbd8ee8d52fa2949c9c27182a4bd9852b2618ad9c227ceb0c519318628ca52ba24c6499e878408e10c91861a239470b3e31675ab24f430c6497b574ef067ce12fa758bd8314c91e6758e55a4878234538a5384c19f62be67a5ebb8c09b303c4799aaa188119ebb97d17f2ee2ee6a8bc8bcb96354e11deac81aac4a4660c1c23546791abbaba7b85a5bf1ee0d56247b99e4fc17f624cf1b319e7b93f48c33c4f46a8d119e3ecf70cf4fd770679a650cd98e493343c9f92357d6705f871986156648d55dc1c2294649d63bdb307596964c618709c667872867afa26c74c2f25bce11927590f1eeac9834bd37)
(br 161
(k 7 14 0xff25e3dd690e56941b73acb38bba36b49920eb2ee6ccb598b5a42ee62cb59eecf87b98e0d55a56748c698ac97107fa365bc998b790b1f6db8c725eb4861865cc19be3851b266b3831cab0c718238cfb1923553f07f9e23842ea27cef1c2648d55dc224d3167192354b78d348d5f)
(br 159
(k 8 20 0x48c6ccc089eafe67d6b04dd3d5ad9331665c6ecb6ade0c9b3e59c798c9baebb85a491aee59dbf1bb2ce895d103b87910a167382428e0a7260428bea1f575cc0c4a0d2a7ad4999745776cc1ca3cc6face75c5f93d6843c467cc512a4f45fb120bb99ecf96b1e62fd7123433ccf864cf31925ac6f98a36c38cb735409ba46c5b12d686a8db35e59d830ff0c937c6a8588bb99a3449e8335b32d637c9e99e19e5b8879aa2fce30668f12ce678728bf1927d8d50d52d62dce348c26e2fce31f63bd3357c27a43cb592f31c4b9b71813125c443cc49715a5671331c6af818a5895d3127f8eb4dd5b)
(k 9 23 0x30a6c438cdd9b70e3216bd87f8e337c394d35a4304678c1aee5a4c58d35bc1feb387fad63dc326394166729a61a660cef1be3dc382695230cf9c2c99bb3ad375bc1a6778ff1be2de3666fad2af8234728f72ee9b9672be878b79832be0e52ee5fcafad20ef314a134a324cd21aba86990f46d592da07799a27472ad62d2246b7abe2ee2ee5a470ad66ec6843245b96f5dc5dd670605b367cbbabe0e543cb78f71deb5bea4683250b16b21e5dc3e9c637c7b9aa1cd48c7f95f1d6d6860ccd0b4ad660caf8c12540cd3129b8d31e23ec8795f0cd1d67782a3427d42be60df515f306f29973342503c479966668a91d62c43bc758f7304952341ec758c91662349d0bb91a27459cbb90f0cf2ee9b95f3344dcaf8af99a7088a39457c72b5a9eaba21e37c758c30eb5bc65c788b4ace5dc2165759310b5ecb7a6e2362eeae9892f6878b7abe9eab63025dc7f8f3072afa6f56921e030cc99c27590b1ee9b89b97e1be7d8b590b2da8787d8ff16e37c7b8eb5d55913d1f619e87abe978bb9832de1c21c2878694be9c2c9864cc1b5e67c60c69b225f56705b4eb48c4dcd31af322c99bb2fa60d6f56439e6dccf8ef2f6bb87f8778e15dcc59235655f0708db1931be60d3728438c64d377345d4ac8bb95921e4689b959715a50c1a6e694f10e32f64dc3fd6f48c1c633cba8f143c6f8baaf65bd5f56d391bb2362ea878eb1e636c2be59d0f1f634c7b4429bd34a34c71870846962728c10ff1a62be7185ad933bc3fcf7136668728e31f40c53fc779ca3ac9d0f73553756533)
)
)
)
)
(br 158
(br 114
(k 9 19 0x5f962428428384ff1b6564b137c3e8cd0bf1890f6708cf1a60ff3ec812b42b670857cdf10a589fab49390b793f19a5f8af961286a587ea1e1fa32637ca58c30511fa5d8db18e7d8ab0df22e06f986589fa3fc2cce12fd690fd2d6584584a58af8e10fb27e43cfd7d569784a5052caf90f17e38ad2385cd09b8344b7286b4838cbf1f643cfd1321bea58b09593129c94a050d772d6b4ab21be34d471472eea5b6a0bdab6744e6aee51c76d9b14b684376afad66dd751bf2961f643ca59390fb2be43ca59892ea286b7b6e52beac88b5833452af627ec6989584ae88782b66f94b2fc57c7ea1e19a2b4d345c34c2fccd2ba6388796e2b658442c7088957c62da10e114a2b5594dc5ec3f467cdf2fd475a4e68274214cd14316e528054e10691c25295a3120952c444abe50cfd5a438650c69ade0cf15a4e4a5132bdac2c8b8a2be1d6ac86f8b72b21be50c7e87d96e33c51cd32b45747e850db357ccd86f9370fd2fd471c1564b106f9fe4bc6d98117f302ac9c2b4b5a15b0e097b11242d5f2b6564a3ad211367cb48ff2b2b79be2be21e3ec5fad217eb7a5e326614b79771d62ce5bd590cf8ef5dc7590b57d395f42c44a8264c32b42a49c8b113933427237c5998642cad5f4f1)
(k 9 23 0x11a38a234e10f312f1e6b48c8ab20924bc34cf31144343cc455845a4229c230416e778e32ba2362244f9431ee3cc789825848d3343840f454838471ad24fcb08718e1574cd2342624fc3499a2a5c5051c5b9375ec7b9c63acc13f40bba6ed08ada82ae89bb7a6446f5611372824a8564cd8648e34dc60c37c77af619e7b8895055d1a21e10bd966a090f01d3c43c53f57426e43cd0aba565e9254cd13f1120f09126855d3850d654302b48d08d798165456d692be649a51824358507d4428f1574549dd3326689ba1a5f57515f3025f429c28656cf32be2dc619c60bf18c509812b66f8db69457cb0b8a12f57c4694314636cc915f15b2be625690f352c4e9a53842ee1be52cfb12f16e878bf192b497d34426e2fc609be2149f850d692fa3454b0e116e3449f885272acb6a192385950df26e1c63446fad25ac37c77abe21e2555910f137255b515f21e15f1466f8f32ee1b450c8121a3446d4db16eb494110d112694f49996048510d0e31de428f08d110adaac206ecc9102344449c22dd6927e52c3bd0f2b43d2b08beab29c85f53910a58456cb0a1e505950bf0bf59c0ef5dd5b2de59ca18a5969366a39411cd60c42c44abeccaea66842c6f8e35ac42c778bb9d69b85d4db21638cb4a1e169216718df1d632470abe0ef1923855f50417537c758e15a54300df5edb53365f9371773245dcc4b322de605c10e119ae2ad22d257d7551c4fc4e49f96f6545043dcb793f28ed2a1a5d5613f4a5)
)
(br 182
(k 9 20 0x2eeaead217702dc709be1c2879fab3879a7eae80df21e7eace4fd5d5a541266089504c8a7250cac86f85485856927e5049c91ada811b37d476d4b08c12b22469fb5a2ce4fc9195965425efa93912f3ca1be34c798e16f41c2978f315b4e4a1bea468114429ba574274c934a6f4588ac8be82d10ad28db9174e5f57145043ac6b4be99b3ce6f86f8eb25c66ad22ce99867c9799327eb493956417151c9f9392355d6d415b2864e8a1ab2b48a08f32c2ae9396550d1832be5a41ba34ca092351c5c42d2a0aba0f334c75a4638a8682a16933eb3961181715f56b4f29a503cc8b9472baa086f8eb5a46e89f992e288a11b56c09f5a4df1a6374918ef0f346d472664e57d064ad233e43c9f95b2c248d412664e4a1b2a7e98a2d2264588d115d15f2c257448cfaa825a5ad0b49be3acca939434c53baba89f9331ed0df4fcb897f57cad86e819a37d7b2fe5bdad01be3cc5938abdb5af486ddc53ea5ddc15a4136d6b3669438c6fabe5c5470588a39615ecc898d5c4afa82037c37cb719a6957b18e19b7056f5a4b0a8e0799695bd4756451d5f0d28cd2bea3a6656c878ad82ee684f09bd0943692232466ad20f8bca655695ec57d8d50415633c2fc668b148ce318e0bf19ab495b2b234a5a4c905990a324b0a827985a4bf192694df4fd0d17f0cfa1a384bd8da9a133660c33d6b43c5ac5ec3c50f6857559c2ce87ab63065d50399f2d63c5770bd8dab3e33c48d7559d170b49c23755f17719f34a5d57b1b638c8985ecdf46c46c33ed69a119f7157b2b6695690e9a365d46956f2fecd835a714d09e6374719c15ec7056f48c38ab492357d470e11c637c8dab22ee1e2b58df2be988bb89f06957733e62db331227cadad219243d0d0e305f8ab434649e646c6da821590bb2fc2d63b99559c2fd47046a1a344b738c788c70c599338cdb063aee5fc5687e8cf64cf321691859ce321a1c642d2357d3f574d5)
(br 126
(br 161
(k 6 12 0x2d219f1baa092345c60dbf1751eebb96f1de4fc6cc588e11aa48c3ecc69b321a224858c9246ba93f57c19a3043ea5dcd99922f669876b485291239547)
(br 163
(k 9 19 0x3753f0c12245a41c25f9171e6cf8668c116e7b9832343347b43b34a16b67c5ecb8b6a1e646d775a44dd7f0c1067c7baee66da548c3dc6d43e8691066ecb5b3e2c56928c38c3685dd4133635ab490a3165c4bb8c1306d2b820f31165f8c71b627c8d8df4fc2ce6ec7b9375dc67d8331211b1eebbb661c15049b99f0a3382255a562df503cb4a2fe28c9b9ba57c0df2b6bd97128ce087b99f1232dd7f50457cb596f19f3b6bf95b2f2b4b8a6a88b830c708b722e9182c48957c8d0d684a9aa1be3ac6991a58834d172b5691173062246d8a9374e50699d63046e8758dd48c72834c5f8705691ba6198322ee288a1de6480a367d231926945f9e611645cdf354c507191b1e608a1e636c36cc929413e5887994a3dcd50df1d625c8d98a1dad22ba37a27c86ad24dd7f0c98eb1beb49ca1a6324918ae84d19a1f4d5066879354951ca1411be5f99b26e1b6918e5294a305f8a929414ab49ca304895d4246b48097336bb99f294295815a42255f171585a506f8eb1b719a5ecc98df3ca67cc097129569266585b51690ee0c92fc919462a436c890e3304146b083acdf5a4c55d40811c2758db1beb48ef3957d)
(k 9 20 0x12f2ba85a6e21e5bd232be10f312b48625692c2ad939066889234fa8ec99716e68467cc9aee2eec48bbb1619b48cbbafe2fe5dc2fe918813066859311717e48c4a97f5ec36c91a1e3b2624e4b3eb38cb8f6ace5dc5ecc4a6eadb2a06e84f5fccf9973dc6f8bd86db3e2462cc6fad6b386f8db2fe59d5b0e31be3ae21cc997f2ce7ba6e57cd50f319219f4dc37d6765467c2468ba6e57dad17b1e643ced8dd3548598aae8354e2abe2fe5dc5fccb8b33546f8ef1a557d5d63417733462a664dcd682293719f1174dcd512312359c8598aae83dca35acb483558d2165a42948957d750f4aee59cbd8bb86cda512f2e2caad21de4dd3356cbaafaa085c4c496b1b6b4842d9f0e31e63956719f1673ecb486aa466dac2037cd538d6910b19216938d675855f0598db324d28334609b64a822cd088316e31d0f35437cc51e60b597708b0b664cd9ace6a82d96e718729f63243342fcd99aa798649d61bf59cc98b396f624b89b69186e90b1412ee668f30df1e62dcc54e438c608669232d2284168451522c4609b634a374469ca44aba0f32163946aac232e23472831cbba1e1e636d233555d6341892ba919832be2f25b9c637c76c354574cd48c2bab7983324355411f63066f8a0ab6798eb4353f)
)
)
(br 186
(k 8 17 0x564a59a5085b2643c718e51be3dc1e63246f95931437c64abe34d4b09b90f3155b10f4c41a6648918c51a6d29970f71be2e2d2af617b34a628d352cafa8e0e31a63cddb15f3c4334a309185eca351cf316e43c6f98aa09aa09b94b314b3942030cbf246a39610a59be4bd5f17f50db309b8bf51d9f1a1565691920791371be1e55918263428e1d87b89b9432dc4aab26347102dd5924450cc107569051c6fad27998a03149ba8eb487612351cc1946d28264f31b62c47b99217752cad94714657d913542deac9b32f62d248cc8a86ca852c712c24e4ac89c858939394698564699861865b8cf37c7985a4df324c55f50d)
(br 190
(k 8 16 0x25e358d306fa5eaf8c2af60415a46055928251db514b0a5947192b49be4e434cf316138404a795470a384a97851c7ba96b08608b7152989330c32be2dc678e14dca093929430ca39610b70795a44c9612949c9ba19251c37cc11471473cc9798a28eb08c48a55049c91ad282a4a39824bc9893326e50425e3cd592c24e438452b4a6283cc9794a4c452c979475649cb6a12f272ac961654cd0694d98b71ad691135bc5bc564af8b4ade36d4b17b2ee565474bcc48a3ac24cc2eeb38e5abe36c57ccb8bb9a636d594e4e5)
(br 114
(k 8 20 0x12f22e4fc87850d693065fcb7ab21be3555b0b7ad21d6bf93f4dc564b0a7219e36c24685a7e27e2fcac8afa26a380a359cff34236d892b22d25fc0c3312a5af61125191737469830cdd1a6afa8e15917b6b44ba8e354ca95f4dc9888598328e43438c869836253f37c2de2fcdf21e37a114ca89bad208d2dcaf9aa9f89b8d556c98859c89a6e17b4dc9fabe34a5a4d305191a45cdd51d6b0879372dc448d68709aaa38c1a96b083069f96f6b4ca9a51772c2654c497931660cb38df2de27e31d5f67c37436d3f2b6758d2af69caba16f27e5285bd4306692f50c4fd3357d6915f5e498814a4fc6aa86b496f56405fad6919aaaeb1a14a2646c433c4c959294caac225e3544fc6aab215f4bcb08709aaa5ad219f2f66f9310930569694dcd2ab24c442c13ab5a469f90d3547053957585)
(br 134
(k 9 19 0x9f9e623451c469ba0f32624dca591a6084fcdd1b69c8b38c919e5bc698758d352ce093f18333e44c1249fb6a352e09be16eb08daa725642ce799612722b2324c493f0509d91c4f31825849cb8a2298a2d256cb395f0a390f50451c7b90f695db15b2be5bc28e3dcbdafe31da521ee083dc5f8c9246a396728c9883dd7f4dc2d2d287999f2f6714bfbb619f1b68b8df2fe43cb393728d4b09b95f19252d7f56443d3f00ea8e3dc3263dd415fc2f6a3a46246ac90f2620459673ccc51a626d4b0f74dc116798df4fdb53543745082f6cc9bd5046090a2722961929f939564e49ed0c12c426452c0a8dd384a08b1169304850691221ba429c96940b090a6087f9be4bc709ba2ba3ccc90cc9395744bd5f2e2585417144509799f3747594b071a7e4ccc4ad20eb315711714c40c93cc5d8df3846f44e98a1929fab22961975a45b93f565370dd18a0cf9c236d2f16e31479162a08564dd161694a08b11829c94a0ff16e324df1f6584798eb1593842be4fcc4ad21ba52c70ac21812d2a586ea7eac8ac8a14e458452c98ad24e541215ad1772b62be33662d6952c998b095b1710c25fd4b26eed8684c197152c9b82143687930652d41574ad9461bd2eead9330df266afb821371eea5ab2064ace65cbb9e62dc6e85f9be43d3f3558512f1e65849886cccface6249f9830df26617b4bd6917b3dac4ab6a09371614e40cf9b7294deaee624c5ad24e4b78b792f31433497a7e2de4fcd550c0e15bd2f0f319f3021e6b7b2e7053f1712fe60d43272ac86f9c1043c6f95a314518de8a32356735433e5dd611e61ba2cca31124a87984518337c246504f31be6aa7e1b33cd5913f4c4189504ac9be255370698df2b2628d14e55d65450c9f89f971066ad24fd5f12f2f29c8afa82575a50375612b29f9411c2c2857d612460e31beafa82574ac82c4b721e3cd3f3558d)
(k 9 21 0xc937c8da9626e9f94127227e2b29c861ac21868d8e105eda50a33042d1c21415ecb78fb4e428e4e4a09c28db8a4a89f94b2b25849cb6a6b416959c3fc8b95b1926fa825ac8d9310de92308ac4a7eca80cd284648924fc9c9be3047085fc8989fb666f91b2c24e4ac87885b9824a852d1b07937c7893f272505b52340a31e2bdafe28e52c9fa362ce51ca58c11894fd616b473cc484fd6933e3acbd94137c8db2a62836e5ecd98d2b3e7bafe0bf8bf48cc99ee46c43ce3166bb8479be1231b679810e108a313a708f12fe36d0f0e137c24636ab59c209d614b719e7bace1b61c6314314f11b6878de8e12fe6fab60e11e2879130df1928babe0f35ecaf8d321e3dc614cf8b4aee5fc3c4f72be918d78b38f11ee8799f2be498db52c2dc6995f37a3dc57c7b89b1a6a5a62061ad6324dda1e45c8999f1be10e59c679ee52d3715f10f2de48c57c8797f42c48c5997f296718af9be3dd372363cd591670d30de9775a51b2f6718db0bda2e6946d86498e0ecf317b06098ed29ee34203247099aebb3ebd8bf9370c55059709f1c23367b8850e313e1e438c7985b8c13dc95234384798f73364e848ccd8e3384cd089a6e136a594108d1e6918fad29460df1ee3846eb6665c374469696955916923662cbf8c71ee0d15fcc59a15ec1ee638bb9595a460d7b695c10b0a4670419f19ec99375dccd98b3067099719f3160ecac837cb72be3247d0f712328c679bad2bea0d35a429648c9b8bdade6787b8f35fc2fe718f35a5db0bd9a51e42dc0b71acf7384628df3743dccf8e11896fc668e32fc1626686e96e699461135fc8d9b30a09d73dd7b2d260dc103859f29631cafafe06e96f384afafeb4ab2e2a8e0bf70c52c24c4693e504f321e13e43cb71373068582ce8d9c6af812a2c4b738c63857ce318e858624859c66d8c99eb37e5dc1f5673cd234fcd5)
)
)
)
)
)
)
)
)
)
)
(br 154
(k 9 20 0xff1be758b69751de324698df5bc5e4709171de999671771771c242cb68f33ec4955f0cd96d2d6918b6afa64444cc1a6e2866b4d09775e56f0fd2ee878bb86147bad642cb699b3ec216b68f72ce45cbba1e1d645c6087599eafa72a785bc9c84e4a7a46286598b7a6e1926095ad68614c895a30a608f11cac684dd6f15f4e50d5645acbf8f14f43125acc9afa1a13c499ace1af59c778eb2d644d370b78951fa6bc5f4b6aea758cf0fd22698abea384f8e503ac698cf2ea19e609e2384c50d99e2728ad06f95a6483ac6099245cfd4dc5ec3acc989b9ee5ed8b18b2d65d5675f4af8314c11e11e24a8ab17730657c36cc18f75f52510f0fd18a50866dc10df1fad4afa0cf1a660cc50df394f16245dc28ec9b3657c898f3246bfa9e06f9921667095a314728f15640fa8cf3843f4c128437c7589d32472a6e1ca788788c943d3d5745e41ed362684f324a5d41ca385252eabb860b129e90d10d4e44c4bb9392eabe867cd09b16b4c29755e5670a18df20959d0d2fab8851cad22e16738c708bd9be45d0d2faaf864d1726e11a3dcbb8b51232865dcc94343849b9771ca56ab20e110f1d6678a79172ce6f93114726245cf30678b137cc131453c9b86497f67c1e6da98b38a624bf8c95ec8795a2fa3662acf113137ce55754b)
(br 158
(br 165
(k 8 18 0xe50e54945fc92af62c27785a850df537e234ba9fe17b16a6e8e124a574ba83a8df2d2374e551c28e36c3b24a7b82ba92a8e9b8384b50e11fe4e4b085a59f50ce52ea8bb1222e0e159ce52ea49435a625252d269434a5a469b12494e52eaa3b422ea394584ba8b51caa398566c21a7d5392fe6148d8758f321e928286495b55eccf8494e11a6c2ace5d4394928718cf1c246aba5bc64cbf9891ca28692ad2bb8624b0ade5d4ae95b1611af262ada8e17b56cb4aee15b5dccf9752c25bd3760c1251ca5d5770928e56fd4756cb08869ad1526845dccf969342275250e11a67297559d7d)
(k 9 21 0x1c63850d1ca43da50dab3e66d695dcd78b4ace17731266cc99521fe33c5b90b394d6a6e1855a41e21fa988ad236978b79de06db1227d0f2fe5bd9731c2f67881fe71983192548fd1de87aee32a65c7e846d251ca384baafa30ab4ace1de394978648cf16628d1b0fd189694b69855a51709f0719fe42c778c48ef5d50f0bab123bc979d630c6f8694caaee42c69589306bd8362684e55f4b598934a6156910b0ad5accb8d799762477a7e1be70cb58ef5bd3756c6985bcbda72494c992f2b610b1a63fc77b263dc6f86f8f7226b78bb8cd92f5bceb0eb70d371972f67d8f10698e31debb97b08d59d0f0cb8f32d6d2864d7716143d9b19b34a7b4f10c58dd3fcbf8c918242c2b56b1be9ba7e16b2de3dce11a612a1bac296b30442a4ab4a3941be5ec69b8216b704d2b0a16272a4ab48709b72de34c1de878f69e26691746d59034abbac26bd3f1ee4bc5bcbb92f1ee45c5ac608e556492ad21ca1ed31a5a90d1caac92559c78a8619924a33469afa2fab788db3615b3c5751613065ecc596b0f759c585774dc0b33acc91ba3c43346e8e11b4644bd86bd7f322d68618d31bada92a26e2fcc894a1fa1be5f83f46fb66254d31ba3c4e55a456c19b6b44a96a29472ad24953f51c60c34d251831927e87292556c236584ff4fc304708a399a16112a1c27eb2a1fa729ba182494bb8cb9fe42cf10bbb2a5843f47b90d5d4c90f10326bb99242cfd0ad90ab086565492bc20de8678e164cdd95b5dcac98935a928c4aeae6a6e2d61d46085851b030a70ad645c85a6e1b63250f3f59511b1ee4dc878649cd3f486aea3ea72b3605b2c45c836a7347535a589fa189384ad2c2172304788b596734c3046f8f71e63ac788b59a646a4a0b5bea7a4cd8ea6f5855a55d)
)
(br 126
(k 9 18 0x69afa6145b8609f648c10d5a4b796b2947295d079ae2c29b616b30ab495d42c2ba759310ae96d2ea224eb24a2daad93157c2be3dd5d34a5bc2d4bf8a35b4dd0afada5f4a799b17524ab087097519a2e45ec384f72347297d0c99b630cbf9ba3255d48c112d783f9711beda9e50eb39419316e8b8eb2c45c8799e73147baba38256ccbb4a1be1e63acb55b56951c06d8eb5f43ec6db0a64ad20528b55f45f831442b2e7d9775a4f33062e21d6628b50c90dab68e551c8795f4bc1e6be97f30a0f33367b95f30a1932dc79aeeb086995f19343c36d675b42da4c492abe16118abe917375472b69982dcfb99f35a2f6334e09ad1ee1d697afab49330e31c29285a57d51c24aaf8cd2ee1de8b8719852b648d0b1922dc7b8314d31de1893dc2fceb0eb1be729c2325475741d63bcc95d5371831e636c0e55f4b69b6384dd17d35a59cb6b2619a45c79aee0a55ad850bba4a5e4714bbb0a4a89b9851e697859d251232c2645850af92636c919675b55b4e42d248d710a13caaf8af8f7494bc9392c20e11ba8b8e1ace4bc2ce51c8b8c957c1b486ad242cc51b728e92ada22e4ccb7b2a11b0bf93e5dcef25e37c9288921645d5f0bf8e551d235d543)
(br 134
(k 9 20 0x3ec19e64d671b6384f31ee15964d130b7306246928af8bb95f0eb1cab4891ade92ab20eb1466faea1130c992537c72ab23dd691135bd2f4dc16914a615933cc635890629e62dc728db4bc8796f4c4694385251770f72eeb48629f679a662fa1ba1f645c9b8db53c4dc69adeac864c92afa43cd298322eb6816a6090f1a6374bbafa3065dcd698d30aacace18325e3cd7d2ee1ad2fa714c8af6acac20eb33c5dc9298d5655f0bb9d65646e85b4e31ba5646da1e099889714715595d43ac718df5b55f56d390518734b4aba3ed25272584ac9fe24a4e46fabe19a38c709621972ac5d8c19d62be6f857cff38cb70e11f617e6f95f4bc57c57ccd10e28c57cb125e678ca8cd21e3ac334af8bf0e13ec6b4669c63ad2518232aaca4616a4bc6086152f37cc90cda9e584ac8978bbab231cb39f62d26946c4b0ade2e4c916715d29e59c75aee1c52c270ab2919e69f8929391756cc2fe6093924a5d55f1252ead08ba9b35c40ff615392ea09719a2b270a1e92870a5ebb87157d2b2574ba925059d7d2b27f9be1393fc589d62726e8979b3324306928b4a5e708d34dc2c2c28c11ba3946f9a519321e3946d9614bc1a6aca72146baa2e25e614ae9253dd4b09793f1251d64fc7b9772eaac9f62723066ccc6ac2304b69ba34c3125dccdad21f658434b4a71466cb4ada4954f0b095939433497b4a1912dc6f898a2e694979675b42d2334729593fc708d34942627f87f9be45c64aeaaf8ac87155919558457da524a5b53f0bb9d624a9f892ade24ab6a9e33e3951748c5642beb39771d67157552d43)
(br 110
(k 7 14 0x51c27c33cb322630d7f0a3a964fc3a94f62452ca381ec752151b71451cda8a396eb0828c599fe6084c8715472be186634518a3af6b58352a58bf5ec9f94f624df39452c392a59f527eaf9772c232643c26ecd9774fd6b61431236a614cda361bf2b6c4ac29f9316555d)
(br 146
(br 174
(k 8 18 0xf71fe1d664c70aee42c43c778f71c2b58e29ad57c00ae708f12be9189333c624db59d0f0f31c25f4ef0bb99a1c2bd9691d67b86ccc319e5f53752c246bb871a6ead8df86edbf3dc35e6a4e130a33d7710b1c621691a6ea78e48bd8996b40a33c57b1de35a5d4eb33e0f334c758789675ed2370c3ce3859333e5dcad8705c318b67d237343bc3dceb18618634d9f0e114f31669831ce13dc274eb48daf0799231de2fe2fe64d893066fceb366e18625f51826cd9f0bf9cf4dccf8f31a137a70af6a583f95b1fe1a1724ad9c218633cc11721de0df3c475983296ad8c13142461f5c91a156ce50b10eb3945b8b918e3149d5f45e4d499731637c778ff57d4718336638c5983c467b125b5231772e23c2b5a6e1ca3c43345f9c61c2c1abe0d995f51cbbb3e2ee36d0f26ea58dd9831895b448c3aabe3144ddc55a53f)
(k 9 19 0x191564b59c25d45d4b09c52a472826e6f8eb3146d8f117752c33e59c919771b6a59ca1862cc704db1c62d437c4dc69b32628dd875860d6f4dc56d4714752c6d384091ab6b799321e5d53717b51c2b6bb8b799f4dc6da967287989b9be06b29e7198236d715647a44e8a5947395610bb967167246a59ca1a513a3954f2cef485ed230c53acbbab22ce734c89a92d6cca72be814f28646ae211a72ad238423454ac21cade845048d3f5847a5692e234a644b4933037d3756dcd564a1b2a1ca664295bd5d4cd01c44696a728c51c21c251d910f21a63269b9230b927e2de4fd23182af98332a668708c518209bb1610e67d4b21e918718a134a704c13355908d06953f1830499a30a2d43c88d32239466ab2bc83c84a8c53342be629a5564b3aea07d89505a5a932045284469c22e433cc10644a1ace5bcbda4652c704c113f26e13f50c4fd1b1be3059f322af8cf9cd296d085a99160c2de4dd59654cd4e41e63acb534ab88b09672be19151c9b9672bea58584afa8e2b2b3a3635e59d6f0a5ac2ba8b3ae20b38da2b4b516f13752ca78a58cf29e589ca2e4664c14e57d6b40cd12aa1bd23cae29332725f457c6985f4e512a2d6c2ad2a7850c684d29c533433cc153d71057d674fc59c9f9854e4998879eeb0b1a2be48c5f4c196732257c36cb3a6648d4f25e2d65841762fc638cb9f67085f8cd38c6f8cf57c6b4c5a465a53f01f6708ef1be31d3f57cb4a860db2de33c4b8b50629d669afa05a8bf38d3f57c59cbd8bd8c15bd2351d6d)
)
(k 6 13 0xb497d51c5a487a7e5ec6346349909d15a18a2c438426e51d6b28c3e90a18656ad25f5c515f1a93eab3834ce133e53cbda8e1e542e6dd693529fb1216228e52c895d4df)
)
)
)
)
)
)
)
(br 248
(br 206
(br 154
(br 120
(k 8 17 0x1be2949c899051a962de9c94531421ea299916b5bcd55642ec469450df1a6588d10510fa284494798df0911e61f4b31823485fc20c608b31d66f87f9173cd4b2721395bc6994b1d6ac91a6286892a3b268472c5fc798df10c498bb1231e67ba962b2704d0a8a6aaba15f4e4ae8d50c3b225ad455b437c0919ca37cad8eb1a2928bf8df1ee6a859cd51d679abaa58728d10af99159c5090f564c2a7250c4e56d2740d4aee684bd87d4941f46faea1bec88ae8df604ac9433953d)
(k 9 19 0x43cfd0ae97552ca19453544f4529a20919aa2755d27a604e106a9391a2ae98930272821e9e94328e529710588b79be266a1848cbf29637d395646bccf95b5d4a29ca5b409d30c4c9fe33c264df0d3246a18d11e656824a428d2868a295f3027e8af856d7f0a249451a9605152d4314b624b686f467a96ac8bb959216144b6a8a6a824abb84e8ef0a24f456ade15ac0892a1e15a99843c9d5155909d0fb2865ac9287ab69c2c88225251cd0cf37cb115a2dc7e93912528637e26475a7211734c92a66ac8644f094352c87a8a26e2626654b0f734a244af838c798f765c43cad13721e2b49152d5d15f50c51d6d13714b3dc878e309964499ab221e564c896d514d5056848c9b9fa4955d21e4ccb68a5a8a7187b94b28651443c7bada0931ee33d4b3ccd509290d0fa2b54b04354b5c4ae8ad4dcdf3040bf9bea5945272ae83acdf0b3515590eb0bd92537c7990f0df19ebfa964e451d430858b12723055d515e13148d1230a1abe56ca38919fa4dc15d2ea2288930cad21671852cdb26e7b88793729677859caea9679857d0f2463cca599e1ad2ea214ad137294a29be0c32d6181274a2a8615d2463689d3cc52c7ba72569251472b252c33c5d8bf0f65689d1ad3f4850ae9812467e90d254272ac945294e107126e2547e8cf1452942b67e977274b10272879862da4e487a4628a529c21de6985754b28a04328a7354b2da4dccf1593eac29be6294213d57c6655b2da18e3ad591e650c50d23037eb39e636c3ec37eb39e65187f2865ed7124a0ad95f37c79af649434c2b4989be3ec6d946ba850c6a8f367d5909b88d494b89753ad4b17530e5ecb896d1373547e96b43c33cd798730a564b79472b62ee35aba8799755654b514c9)
)
(br 106
(br 162
(k 9 22 0xe509a1e4f116b374e686e9671e26b4bbada30a306bbb4a0f26841763c8f11c21c243c31470ace4e8dd615410d11ad3d266567282c885b4f1199734c8837da1505751170df30a5d4bf96f22e27d6b1c1016f614f32fc878f14bd950a197b21edb8798e364d7759d69187003147943c4e8df18251b524fd8737415a21e36c9f8f725458b0e78ad61d127e7056b35e784e6b3211b684798b71ee67c30e5dccb8df22e5ed9f05ba2e898bd8589fa7bad6b483dc6f93f0fd1a2384e2a1e079374d30f709543cf117f21e4fc8b9773b212a834c997b715695ada51972ee1b665d872ce05ad0b3c465cdd61da160c2c4d08b71b61a613e7e815a67ad62dcca9b33067082c4fd36c78a1e0f238425c679312ee60cb13dc3c47b87b9b65dc5ba2e0c53cc878e30953c4714e48718c52ee60ccb93e58879b7a9fa82ae8bb8e091316b3067b97f574c880e32cd7b1be664729c12342ceca8bf8df32ad99fa17b332654f32266285193f3821c61467b8f234a10e37cb7166164389a26e81beb38db226ae8e533216236c89b826985ad993256907b8f21161f47082fc698f25685dc9f8e20e11b4c50c51f4b15741c63dc70aba0cb97f2cc6e8f7574a31624fc952eaa0a8e019eaeb4270a1e2867b9170c29e63dcc91cf2fe1ee5fdcd34a2ee6e8236bb946b485dd7b34ac88d087118a6b57551c5743cc7b8e151cc28c917b1676142f634cf3575a150428e3dcbf892af6ae9912ea5bd8352c374858c90d12862d66bccf92f12f59c2d63ccc52b650d7f2de0be50d770e55d5bd17728656cb794774c32e6f9431e64f8979772de2ee325433dd690c996f4bc42d3f12f27c4bcbaa1e3dcf112f1be65c4f90f1ee0cf5dc6e96f3843dd4352c2346996f2161930f3286a5aee5bce164559)
(br 146
(k 8 18 0x6f4629432be32223464ade2ee99861cbd9b32fe5dcad93326eaf87984ea4634c37c7b90d4dc3dd6f1374cd5907b83c4f733e4fd430cf315771a61b637d5f52d6915f04692209d43ce51622ee68a96435890cfabe2dc13aafa9604ea96b48c95658503dca1ab256c9fad2b883946f8f75a433eb38cb8e51c22fe718db43c26cf7067b425653752c48c46c4d8df57c18e13a5a5673cc8d8df31443cb74fc5fcbb82fc699371be3dc3cb3e07967ca318ee68cf8bd8c4afe918a59a6246af86fa6ed2a8eae818e43cf106f8f359c3c8cd1b65fd6910f1b6af9434fc7b92f2662d213e4355f56c3dc6f9335641b42bed299127e918c951d6d)
(br 182
(k 9 20 0x19f018e0c9621e569392a387855f0a3ad256d8966451c6e95f322d6864c5fccbb4a9f8a3af6664afae203dc798e32341e4dd51c64ad234c16f19ab4a8e918314918c95a5671e51c1286b797557c61cbdab618b5a4af89195f5d55916f046ac26e8d32be56d3321e0d29466544693233456cb12d2a08918713262dca18cf0d2ab6584628b78cd324b48913cc6fa7e868899832f670c3cc8d9130ad38c26cdb1ee0f26ead21675a4d30ddad26944687b97b0b63762dc79b4a5fc5a4b31bc67c6e83dcbdb3660da516651a460c719e6e97f11a1b6694d9ad2af81c6cb8f733c1b57f177374598df08d8e13141be33c919131a63c95a0bf19e315e70cfa4633dbb062ad26f9621ee33e5fc2cca348c34d770f72ead0932a3826cdb19e48c72419f31c6fb0e46cbdb8a695470e322ebb81322b5872ee718569c23c50f56c64cc39bd33e0cd8f2b49c97a40f737a6dd6b1e5a10588f15a4e0879b42ca8684d9bc267c34c798fd0fd5a40f24cb42dabea392ad8c9a2137a2ee655c95d567086ad2684bb97557d4115f1b31ee664cb9955a55910f22e5d4588f74c446c15a2c5691465b85b86d9693a657c4fa3643c639fa1231bb19a5656938d0b0912166f8cc83344e9676cd6905f89b0ab2ce628da17e4287d13a0b21f44d89d265413cc0fa182265c534a85864d8718e4d86f90f37431c8799a21e3745f8b13141f4668792b4f14fd5d)
(br 174
(br 159
(k 7 14 0x2be3741662fc5892314e7e8b71366d8b38c2a3616217f48cb32be0bfa46a396b12359cc397e15f2d6b3a6e7e82ce5656948c6e859d233f49b8a32dce3071ad26f83c448ca59971e2458bf19f38612233cf12d2b398a0c51834344fa820a332a6280ac51ace5fa467e9e61c912a3340e671ad28795f26e05ddbb2b25fd6938c5a4389ca918cf83346d89531c6f8e618e36d233c50b)
(br 152
(k 4 9 0x2cc1f45acba932718f143c8b8f70af93634d4b)
(br 165
(k 7 15 0x2f6624f32be0f2b4ace61c6d9591c50c49e634c3cc6e8e31c2678679be518da8678df6949117f2be19f714d28df62434d775a40d333cb49e61666faf6a381826f8f35ecb48e11a60f35ec67ca31892e2b4a8e0cf9771a651851af65a4f319e91834cc289b5a4519b68b8c48c4975226a389314756451ce32ee9b82ce38ced8de3c4bfaf6564f71610e511b38462b426cc5d43d97f0e528d2304898a234f10bf9c623446ce1564384f717f36d0f)
(k 9 21 0xe117e614cb8375c119f28c78afe17f06f2fe718f148ccb8438c71e22dc7b99e878518e311e6f815a8799e2cc0de615231751fad083785687d33d6b38c45cf106cd0f2d667cfd16e6d86bccfaf67985d4cf89d48cc289716e33cf70628f25d47e83c4cf1763dc1ead62dc2c44e8b736cdf59c36cd996b08d96b2ce69859cc19c615a678c738438cfd0ca96b33e7e9b63c50f1231692ce6da2ead843c718f125c38c6d8e13743422ddc32361be4351333d5f0db16614664cc597b2fe7b8cf8e344c1be5f8c71b62fe368628e333c5ecb30f7113264dd06f8dd1ee7e92ea0889870d672ea44c3848b8dd2266959f504d30b112a3141e6cf8f725c654d28b31d33864065fdb332a7e89b226314bf19f22612a2b4f71a26e837d6719a2c4d35a41c63dc7995a08b98a3c8fd2346d4e68ddad25882f662cc39bb504e68c3ad2316d28bd8c72ccf30705675ec5ecf71ec6bc3dd672dc5ed7f1bc62c19f5ec698f759c539a516c10a16cf75fc0cf5fd7b2cca348c246c59692feafa8e00f4df1c6899672eab58718b71e2bb95f22e3dc67c5acf748c6f412a28cf71c138d2303dc991c6918b72d66e95f0e35ddc911305685912ab39c61c66e84a9e25d4059cbf5edcf32661cb5a4633cf768408d59c0ec5986f1466f8b49613946ea2e0b72fe2cc6f1a671867cd318e3751319b3166cc1bc26ca31c6bd8499230de182718e98c7182519fa1ba33ce13dd470c9a8e38ccf8d316733e3c50f56d372161ba1a657ccbad207156f42c879e207899e3850b0e113a87afe0dd43cb38b32fe71864d6b2be6f86e9233dc3c5754dd59)
)
)
)
(k 9 18 0x8d95f3365acc48af99567c6cc6cc48b1267d6116937ab8931022ebd9971e4668e5038c7b8f2bd96f3f5473121bb3f4c48b49235bc998d99894fd6113f2660a31b63354727e4bd690649ed1a6b4ace625432623b64fc1be5ec76c62cdf0941bebd98b3f47907e92a2b4cd5a5410624cb977266a3ad21475a57b1695bc6bcb7a8621eb0ae20c72d2b7ab21e659c60c518e552c2461bea59373baaf9895a49885a46f3b628d7105b8f2037de70d63c992368a534a21470861cd09892be4d9322c5410f31ed1463954b2d24dd596150d0a38bbb420545dc5b8d318a15f24651d9b695f50d1122a1ad228e1b644cdf0bf1a62d2919e63c81c46289945c5a4f31433dcc9048d475a49b828eb8977342b4a960d352d5b76c28e7996128617b5c4c1b4a518878a58e51beaf89b9a61e66286992350c2867b8c51e664ab205ad711bd35e434db8e5655475a42e2b4abe05887d51d694c49990f26e0caad24c5471d157d413f575)
)
)
)
)
(br 82
(br 162
(k 7 16 0xf12ea2d66e83d2655871e2c2ace10f2ee6eb4a30aa08adb2210f1be4fcfd05f8c11c67e8df1e28583f4dd50416f326728c53ec898f321e3c417b3fc5f8cf22e43ce51ee3cc3fce35dca0aceb481953f5bf2ee3146884a8790b734ac89ba1fa649415a54706487d494728e99850c98be6889d0fa1be3c4798368eb19e4689d09d494c51472de5dc1eeb59171175dd4318a6e837c5998633ce55a42eea18df2720f1272469ca0c92352564559)
(br 146
(k 8 19 0x19a3846244dcc4a7a17b366344bb8c94f499abeb48b387d4c92d2c28c1b32ba8af99f30233571021ac498767cc087889e9c6325772eab4a861777d4ba9894e408519ab88d121a48c7dad2246ba875821eb5847ade778f71be2dccd0369de3ac4e98a0be70842c5983a315754dc2e238c2ee21599385374cc366142cc9c15a40bec29772de6482be2fad2644d11c938417ca190f46c21650895191385814f40cfaee5bc8d8be708c50e157cc8a720b890d0524690a0d1314114689924e97579413a4f4c91f5590e79332be46d5915f48d47)
(k 9 24 0xdd192978c133e57d6916b15f67c7d5675849c83cd2f14659c14220589336b49313061692145a46296737a56c708f22c5410d29c9306505614e41be979370c93cc9c8e15640978e31e4228e515b33e5ec205713f41fa72b1207918a7e89112f3947151d69171037c758e35ecc39fa0cd1927eab6625695041923943cc61861d9f324f29fa6241927e8e2b4a861411f643d93322187044a5e5dc5199a3ba61d913ca62d431673f4396668e519f3f4b39b351cad9895a42ee37464a8630ad99894fc5a47f4918c950cad93f312b7832659cfd36662d693065bde103dcc4ba660cb7a8656d815842ce5bd3f26e43c1e651cc514750d695659543418226e3250d1022546259938ab48648fd0b591728e4dc30ab59927ead25055b050c369821b631c778eb1927ead2af86d4c90718cf2346489fb2a86ac22beac8a390d2c23ecaf959236504e106f90f1926d569272688cc8d126e5ac071b32345475a5a52c20d12861433bcad5a4b091b272ac87e961654584b39692b28787a4e0ad2a099a1395dc5858928651c4dc87abe18358450cad9835bc38687b1251c16f6dcbdb4a4e55f644c285dd391c2ac837d5904590a0fb38c859beaf8bf9de12f10aaf99328e5b81a26fabe3bcad06f27e42c1f67187db6664cb707d96e3bc859beb0828cc31b61b6af95950c17b12a5bc6d57cc485bc6d8c757c9b9027ead272a7a0c9ad2cc9610a0b2a3ec32e4bcc99235a47d90f1312d2af830cc9ad248d5b0b496b51cb395f5057104bd475a49b885a7acc84dd6b0c933eafb0a7e89184bd6951c1c6ad9691911373aeb4a8e2ee1c65eca199b64466d6957c57c2bebbad2d09834f4789ca56575)
)
)
(br 70
(br 162
(k 9 17 0xd29822f649472860d872966e86bd87386e68208ad1baa0b420824f45acbb9ba34ae6b320dd5040c51babb8bbb06a59412ded0851da5177382a5b33068e890f2ee0c51ca3c4e0aeea596f0398399e6628ad51c3422b4c5505ad1251fa3748586eb822043146e8b142a18a224588fd51c3f54134216b3426e9258355d0c3aba069a9659cc514b3757715b42c1baa5a5e33e4bcbb8ad18aa3b322fe3f418628cff19e42c5b85b90b19e928ad058bba59d435dce55a459c9790b0678bf21e978b72b625ea39ca0709661f66bccf1d67997f1c146c2d28d8953745043dcc196b374589fa1ba6a4b49caaeb2a1251e6bb872a8e66464b221ca10a0df2b4e51e232417f37c4513a1a63681be3bd9927cc50dd2549281cc928f15dc37c4eafe72bba2164bc5bce5655690dd3ec70408a49440b320b113ab49caee8978c50c9a5e46d7735ac5892ab65741ece89ad070b261863fc7ba86bb9470e10ff1eea19c34bd7f0648e11cabf95b60c62cc1adea5850c3c4b4925286ca9ca21660d991252ded6b22ac87055b1412ee834d098357459c6e93903caba1b5a13522cecc8ae86d5a4c51694956d)
(br 114
(k 8 18 0xb48d30918c55a5472b618b2deb49615643ac6245fcb39692be7f9a105f8dd1a6c4828c669ba7f82fc893bd472b20a333ebf97b2d257d3737c1d62de28c75ab659df536a9caba03acad93722e3bc6f97e374698b72ceae9330b3962b4a8e4e4fd12f0eb246091315a152cca83ac918e3070aee57cbf99e878ef0bf9d61d69195f51c2046b4c09a5342a390b2be9baba12326e7f8df4e4244518afa723ac998af96f2b650c26ebba660eb5dc9792352d6956525)
(br 98
(k 8 16 0xdf59c97817e6fad237458a8e4dc4dc5bcde8eb5a5592822ce51ca080f31e5693b2307069c137c9c8d31c2d2844d472c22964a86f89516e9b9390e123656451c7f91b182a5870a824e5b53741e4ed86f86f91b2465a4dd51cac83ac1cca3ae26f90d4dd9557428c57cb097151c9c8a3a8230e5dcb3989266da959037cc191351c2d268547435b541a4e4acaba01be5f9592266e8d32463cd47575950609db2b2a39393356d0b497137c708cc8eb192085ae21b4869be26e5fc979d6b491b02cce14dc69a66332604704cc96f735395646b55d1331de57c3bcafaba784d28c92da1a60e119eae9d691a8e03cd472eef090f59c19e498d2a8e9b8bb8cf10d32491ad226e3bc3bc604e11ec97ab21377d53952d25)
(k 9 23 0x1772b66b41ee678e116e285473742362dcdd334ac8b1262ae8c082049b8a1574cd1e29e828c2d66091b2726e8e11e21baca82dd1b1824e4cd57451cb48d29410f321643c246a39c63dc7799a2a4504ad162030ceb23645cbf16e3dd473746093101ba719932b645c698eb51ce116242d3703c2668eb1baa3b2adaaba4e4fd0d09fa1fa584cd1e22d2584ae8f70a5a8e5bcad95d2c2668ae96134c758ae9e22ba70870a1ad2a7a4a851c619c633c51c60caf8734f09872bec48cf1126a547342ae8c08a5abaac9c23241d13eaaea6e1c656c8d96743cc8842d6b2f617b33e64cbfad6d981e577684ad9992ce4bd6932a10f2ce3dd690b58e31beb486fade9b92f56456cbb8e34cc61cd08c18f356cc896d0e69423bcc88df565390d350c1ee3bcbdaba4cc1ee5ed5d1a65c4ac8bd9c691a8e3420879c23bd770a3b5a75d7b17706bc815dd7b6841debb97f60d5d2725bcc885bcbb8718ef255cd3223255909b8324812b21f4ef1ee33d775a54b3342be9e9892e251c61c7095f0b797b2fc56ce31862dc698eb2bea380bf51d892be5ace14dc60aba09b95f574e14e4fd09b94b2f60a9224ca8973bccd04dce989f1de4349ead2ac83bd6952cc927525)
)
)
)
(br 202
(br 146
(k 7 18 0x2ea60c1de1fd6f3221711de26ccb9b72ceee8c55a4cd0628ef30c19a588a118a3250b274644c397b2ea9e85a46195b334d6a665b41a24345b4cd1ca3f464ad24f53f13325e5fd431670d12ee56d693222b6ba8c8ab22b29ea8a2662da5ec7e93f48d47)
(br 114
(k 7 16 0x1751591faa28204879594bc5f83ec5fa5e50cad04dd472c44bc4495a7e8bd82ce588c551cfd2624dc3f4c4ac2564a2aba3343fcbb92f0ab17e48d47062a5eac8564fb1b62ac564d350d0d5a451497943089286ac8ac87e8df26e5655d264dd04bcad514f1)
(k 9 23 0x33e79b8242a824dc78aba10a43d592c20855757509527e6b4e096d02cca327e4dc950521de06b1664a82936c8915209f3cc4fc951123c85193f26e10b36c778d209f5049193f26e2ac852841de48c9504fc9536c6f902288a089b871902b49620348ef4fc8592a12e504b1114112a38758a712a0bf2244a9522843522a48933456a8270aba27a384aeb0a040a824dd232b64f4b4aea7e83b9e92d219e3fc099504fd23619a1ee6d8cf1663ac3fc9921437c598a15a40de28c188591867ea461421be4c8b0a46134668a2a39311890cf1fe6f8fd4dcac81d31a44f88519a7e91b36c7fa7e28e15b4dc7b80a2284951466684d15a0f2214a918319a2ca8e7e827cc48c33f56b016459a8ea0a36564e104fca393233456c19a35a8e708c33f4455745a46488d8450e49b667d3f574acb0a6e84492321e2dc4f48793734c2047993f1a6718a90a130232643cc095d584ac92f3840b7aba5c4b4a8e7e93f07bad2979ba8681c28da8e28e6f95927e0b498645c2b29f94128e6786793f2dcdf0a393f37ca189f9e675845c9d19a574dd06e941584b689baba564e113f28e574a096213f5646cd6126e2d216937c70ac22b49d01e56937d753250d0758dd1922b50d10a2542465a54722e1f69990f26e10d246a3a8219a9fac22e25884fc7994722e6face1a126e2ce144ed8975a43ad2351c1e66fa7e1866eaba7e98a2b65742b5413225d4b485a46883c4c92d2568e12ea1852d26f9fab38704166798fd59c7093f50467c28e6faceb48f15746fc4e92f15aac98a2ba43d3d15b3d217f12aa09871fac284fd412d227e3dc382a090f35e709fa37d5d12f21e6455937545)
)
)
(br 214
(k 9 20 0x608da95910d3ea51cdab022b2cc8af9612822b22c4a58c943478aea0b1714304509baae98a0d31ba7e89b869182ba82d0a14349503884c9b12e2564fa941214150c910aba8649892e27eb0a1fa9e8664f09871b40a118e9c81926459317c4da6e2ce87ab24fc064b3e43d7719f386b7ab2a599a09f9671875b41526e384a1048ca1734c50a59772da4e49b85087d1621629b98a0a9e2ae8798d10f13ba2b262852c9c942644e13349527a066870beaac8608e11593356d28433468b2219a64a1a1b627eaf9912724f43120cd1a691a8e4e49b93d1c250aba7ea4a18713a5645681e25057b0c12c55d30a5641531416232470a8243cc89faa28ac9451590c519a03d264ad5744e57509f87112a4f55d0c52ea66a4a12aa29e2734b082febd84c83ac694fcbda723125ed611faae852cac932869ba72813e508c15741baae9811927e83243c98a0b1192629faba86090a159124569410564afa5e37cdd1622e26090a5d42be649fa2558527a14728652c3ae9b923564cd0b698119eba999038495575e13141ed3325bd592e266b223f4392af852c8799a3155927a64a4a0c1992644a39faa284f486ab25841a64c84c9be3147e961374a297539445)
(br 34
(br 250
(k 8 18 0xd29412d209caba6eb8a3241929f9fa3d23442de7e90d1ba5c4b0939182ae8604ee9ba5a49eb0a4a9b50a19b321a3047e8cf992334b887b8689de57d775a42beb494328eb6939019266aee1be1de284cd12a9b93d5a41ee3bd43322384c295f52c9cab218113f28651d6d2e2644605590cfad65bcb899119f61d69334296564cd38413a2556934430a61c66ad25c4f0992e2a4a19a5045a452ccf1fa9293d5d409f1691d6649be344564a096d3849d40a05c569494df15928e7785656d384cd0cd332ba8609ba2ea1be3ac6eabe1e6b38c9185584fd3140cf2b4c889125e0a18ef246a5aee0e66447e93d21ac4a4ab493903344084e8cd2c442ad292939302ac89e8bb9a15a4acaea17727ab4862d69332bab4a27a57437c678cd066962204574c895a9e8c898919f61c66a4ab4b8a1fa2b4b08df374e5)
(k 9 20 0x12f27e3249d09d21437464ab22c4304648c52625849c9fa07e8695a4a59612d6668d10588df19a286204ad0b13f56934a728b58956153d0204e3664b58348c1169216504c53f4448a385dc5dd7b342b4991057d912d2bba169e9ca56575057d9114232577061c5db7e17f3f48697b6cc4eabe2d642da10c51623f472b121ca3143e8628cd19e48c79866992a586893abbad209d19a4bcbba7eb893935209b94329625e7b99713737e59d910f31de315773343343e90d3944dc9d30ab489b873ccd5dcc29994cc2c4408c9142ba9395652505656927251d251fd332ba8ad13a3756d0614b5bca25425e30c69ad25dd593749e8614b3ad651c325753f40da3f4a3ad272a8a0c10708f33b2508b134a3043c98a0d20a130c51ccf182628ad1c26eaba08113f26e858a91c2668c10b10a3937575c10df4fc858c9314fd03067e88f574b099a3453d15f0c319e3246089515a6e83146ea7e324fd27ac28648b494b0a1192ac8859e134aae8b498207d192644b15c4688a93342bac19591921e50d0b6b4a16d57468ad20fa6498a3127843c9812e256413742c9799a34460ad24a82055910b575b549437413f204709fa668c101e685902ae9611a29e814b2b26f9410c48a91a64ca723855d374384fd15f4f58536a4285b4ae9ba494784d28c39933164bc858c95a46956d5ac18e51d5b0d08fd574e08e137464a8260c0d150c9c92f375595144f4a2817b4f4208891b4a295d2c4628ac9253346246187d8679029e8fd0d3514ad5a42d26690d6945a41fe1bcb494537cb08fd574dd395c5)
)
(k 8 16 0x2be4fc5b9375a4a08c11e211b0925846085bcbd8fb17b28d3915a152608a59471471a4a0a366eaba0375612820c9d91122f69caba30497a1a6d4951411922ba6444bd69375450ac879384382508d11120c33424e442c9bab2509910ac8891a22fad25c41509e8a5ad2605a509b923216ae8e6991246ac9c24a99a3241b6508950e090217e48c7892a668eb0ae9e248cd10bf1a26493a192274788951f5251611592846482da3444ebea368952e212a86a4a374c281f65fd6d2d26155f3f4c5)
)
)
)
)
)
)
)
(br 154
(k 8 15 0x2626dcef22e1926450d15a2de22e9193316f684cd9315b4266ba9675c4304998b518a30a6f4c918910b9e6cd8759851e699ada5ac66caf9914e54f02ee3ed431e69982f6c88b52b4588569c29c9756b42eab79394355927a0b7abeba9bd0b5262b68af9673c46bd3d51c2de53c8b9372eed68508c511a2d464a1a1920df324d28e2b2286aea17538a86ae23165d43c26093162450cbf9755dd3d52c3cc48c719822b4588e113a1c55ec305891d60bdb123ad4b24679848d671235fcfd0629993844c8af9771975fc59cb69e56248d494314af93d0c55656b78416b2b24685d4c494f3ac679311826f8c708d34cc5065dbd2f6624c334248c6786793137ce53c55d)
(br 158
(k 9 23 0x8585a4758929b534a3ec7087da1671b662f643cc3b26bb99533636e294b39690ea4944a9e60a9167394fb19243d2f06c4cfb6664ca95ac37c312395393fc3be7fa7e0cf624cd8c2a161771777a45dd9916b70437d0d694216c19ca312e68c9b0a9c8c19892d6ba8b58b59a6b7a6e46c34a9c97511746c3fc7058722e59d891a50dd614ba8e08eb1fe3bd1b5dc1b6729950e53ad2f43c24a1824956b25e9f88d077ad636c97ade46cf105ac9790d7a4e09f5694294e53ba1be45d892da36630e45d9b6156956c4e47293f0dd0b7a1aca86eb6a6b44fc9799b34a1928686d2d4ba85dc31d3f26430ca9394fb0c91cab4a862d646cbd9750d79523ea7293f5846b4c1a6e35eb386096d1912fed29e506d4b90e2584d289b9fa3a8a53956951c30e5fcd78ada363ec4a9ba0fb26ef089bafe1d45fcdd3f41be3f47d9bab08cc8c4b063ec5dc709d16d4d496d18979433e685372d21c2c4c1a2ce10b61c745375ac3c5471b537abb8384deace5b5a1312fa8509cd21e1fe78b5a9281a11bafaad65a4cd8ea655850669bd39a508929e2ba87e98b1375ec5486f9250c48ea734da9bd2c56906f9de42cbd9e272aba08db22615772ce06395a25c31d3f1de37c5acf70b398b38477b3e2b65dceb4e4e18729ad5bc33e335251ca3755d4dc3dc778b091b3246e8b095d394b3a1e16a394ee9e23361ca6f4c89a149569564494728b496f0ef2f6a38708ef4dcc38b79876fd8317530acd83eac29a54e4ba8798e14957706e9ca5d4d2845ce53325ab123266cc9f93704dc87bead78a337e5bc92b0666c1445a8d31dea386981ca34db32d5890e551d6702fe7895a928dd575ad1772d2614ba85d4452d21616b547161182385892d45a456d391be51ce577419aad9691614343122d22b6d2a8e34c8b8e11fe7988ba861c26d5392d40d09ee43c935dc43cb78ab1e6c185ec779a53347587798233c574e151d252354b)
(br 126
(k 8 17 0x8d8df2d6c296d5a4af8b392f12f236b896b35a2e2aea620c51eeae8ad8649ed3325d4bfada5c43747288d24aae8baa62af8af96724a1992fe5a9255b4b887b82e4758468c33852532a50864dd33faf083e9953755d19291805bace588b939479cc198a3dd5d1926956951c694f48b397138ac28c28c2abe2be6eada17524aafa8e15f61c79ab6998b498935a66cc194721a19f57c374778508e51ba70a8e42d5d0c92ce575754dc5bc2be374c51a518642c9795f15f3156f1c56d430d1b2d2b683dd2315f32ab4a4a0eb0ea48c3145ca623955f0a3a46395615d5431ad057dad19a509910a795b1648696a3156d0952b618756d6d61539)
(br 146
(k 9 18 0x19116a709750c8ac2549990ac969654e50a7ae2394b09bd09fac20e14dc5a5bd564a1b2a159294de9a55d4cd07916a1caac9712d20c12c2468452e2d282ee625611429f971286ca8395cd32265575434624d28cd13f0389323147096a28e3048d0f214f48cc194b0d29a631477a8e27e48c87b2a6683147916a23459d4b435610b50a196f1a6449c10d25685dd4b05a8e49b348c679422344dc892b4e10451ca434c50e104e4e12cc6faf629e48c6cd3742c3dc3854b50c4dcc50a11771332864dd671b4cab8266ab239a26662ae2d686155f1a15a45acaf8c3843d8760c0f2e09e921aaf98956d3925e29e57c18a2755f2e256cb11692c257d2f1c908a3c58903150f246708df1b63a864d233223765bcc498357c57d616b53f1232d642c978d30f10e11be36d3f0ff48cb4abea18628b50f31d65ec312708eb5bd230469c5114f151d6d0c9aee24637d5f0e15ac5d430c71aee6141c233c3856730abb9267146d836687ace58421eb39855dcc3a461bf246bf872b0aac86f8fa98919e71487b2e1c648d7730eaf98352c36c1d50f38a19e38d3756c19eaf87bb0619e918708cf0cd1d691aee06792364c71aee2dd3753c0ef64cd099752c34d872b648c0cf1e2919873cc7f81c2e8a467b87fa6e29657cdf67c6bc9b8df2bef389b8779232be5086283c8b119a795c53c464c9195f26ed698e18329630e7098a7586a4d0b5a3845fdc526e1ad4dcf11e148cafaf6a38c49c5091b8a53c2c459ddb12364cc70db19e8784e9d6788d681144c9e23850f1d6f084c8b69c2e686d8629e23a8f399f1461d4e68638753c460cb895f6b40e143ccf99abb8f216b376cf8df983342c48c4b2e5dd694fd5d)
(k 9 20 0x7baee59cc4ad24bc6ecb398925e9f8c38c93963fa979235bd432b6b09312e22ce286384e29614fd591594dc7144696103a82147546dc50708eab081d4ff304124da8751822288d374624b081d63ce629691d3585470eb4fcdf0c1a1e5dcb48b4a8e4c51b375951691f51895fc51caf8a39a16257b0ad0e2162c4ad21ba296bd969584df3955d0e996f2b6b09372e2d28169ed39a654b0819752ca7abe27eb59f537c2d25dd4b46cb08564bba7eca9ba14b27e14a64cc10a59cd565c54bc17b21e25ccfab21e65f8a306f9693cc72a5e9f933045cdf25eafa96b08ca9696c40cd86b5ecbb9ba645594e50d6142b428652c5a9a50f2e69910628710f2565cd142644750519be36c5a9922c2644450b0b9a1be6483b6c288957da5312316acb5a1232b2a195b6550d5d40cd2261863a8e151c384af9694fdc530a03fd3f28657c7537415f33ceb1c629e57c752d464828cdd192c88c492f0c15a4879232bada85bcb4a8616a9f961272d28b8b0a0979db112afa86625754356d)
)
)
)
)
)
(br 255
(br 206
(br 154
(br 163
(k 8 19 0x5dd5b2de0ff19f32433265ceb9fb6b4c49835fd5d1a135a1bf35a758f74943542f66fb6667d895e424ad49455f43545897d1a1336db9992f61423246897b342aeaea1aabb83cc999aa3442f60bead9e63ac1fcbdaea6486a8d12eac897d5c42fae1879a6618666cbb83cc7f9be36cc10c99be304c528419f5c4be9e63dc3dd1332445cd359c1a6d0adea5839464a623ac9995b0bf9be49475a96af87b8ef1d65ac1d69e97533e0fd1cad6856ae2316b58cf96b34262cd52eec9867ccb9be3545b98b2d6618588ad1823f46a9c617b604c599f1c62f67f81ed251fa75b860df2f62fc75a7a2f627ac997f67c64ccf8eb3ddb30729aa89aba0ae9425f460b125fc1921e4c89893025f4eb1ee5bcb3a4a2ea44c708e324a3dcd552d37)
(br 165
(k 9 19 0x1750d499766c3cd7d2f65e4c4a2e67c37c92a6e1792ea7f8a322ebb97f0cf8ff3ae5fdcb1cb24656dbf19f37e1863549b9c63ec48cc99ee32650cff5dc3fc56d171ed3dc2463dcbbafa0df1ca50da93b628664d775e4810f12fac2b360f30871665fc6fa72be8bd99f2eebc9bd625671172ee0c336c3ccc515a33e4dc9990f1ee6a8ad8dfb3e6faceb889c96731249467c66c67ca28f73546d8d31feb38cf3ccbf9435bc336cb85d4a29835fc779713dc1bf2b4779eeb78799fe15b5d4df9711d7272b7a2e12a3946f4ba9394344e85fce31f6394ad0ee064902558cf3dca18314708a1274609792ea7f8688d321e33c7b8c145d7701aa618cf2ea2b50f1d6bb8df1fe45d3756410f2742b461af29c92511330e226b3959139262cf859cc3aea4957b1d66f819ccb9864c465cc39de246679131c33626fafe2463fc988df1de17913a37ca73ad4357c2f24dc9f0ff1c6b38cf9872cebd8eb1ee1c633c7b93715f3063dc679bebf83d97b0c91ee244bd833cc1a1e37c7b9e26aaea02cc6899e878bf2f621e344e31933ad770e797f5dd231b659c7b8ef1be10a11233d7f1be3bd5f49433e8b97f08117b17b37d891fe3dd673cd5d)
(k 9 18 0x15ab58f11ca4948682fed986952564c694c5aeabb875abe3266f832ed78ef64c35456a1eb5aba0deb22326788e10c997f48cb59ee6a819e5acd51c27ba4a062aeec99d6b7866c62a461fd13ab3a1e39e37d5f0af98a7882eeb395f344b78f16442eaaf8928c55bdcd0e56942ce14a7f8ef3c461c79a46ada724c468435e878f15ac5dc79828cc916b16b67d7d19333e2949cb228798719b35e32666ccfb22324b597730a7d8234648a512e2c4619be34c25c12e598c15b4c295d3545dc598599be354e53c56706aa1e5bc3fc7b90f3c4e68272bb9bd59c3556f6443c4b7b4aac8cd90b2ee2ba162468c19b13425dcc297509f272cd86f8f35f4c50d08d0aba5ecc29912ea8b9aa78ab6a28be8bb8df1de3fc68830438c75aee42cfd15a1fad686bcfd684c4a6e3940b1394688c92744a99b1823cc469e2ae86a4928bd8eb6855d322614beabe0bb98313a39537494698fb0e537c798f15643947e9890c12ba3245ed250a11923c5852faaf83955d59caca1e9e83fc3eca2b22bb917064c60ab2336b6a8a1792947b8df3ed6716d0ef3ecc91672ee699a530e19b35ebb96d1af1e2b397f48cb7869931091ade4ccff1cb22e778df57d43)
)
)
(br 106
(br 162
(br 165
(k 7 15 0xcb9be43c798730f325e0cf43cb392f22e37c7994621e3cdb3035a1e65c7b8f31c6ac8574b79e132246a4a70859cbaa8e5bc59d1734c09234d170c599f51ccd97759c51c97a4a2fe37c559c619b59d135ec3dc8b9832de59d43)
(k 9 22 0x33e714c1a1e37d9706e9a165cc18f317ec38cb8e11c6bf887aee1e62263cca30f31c660d8707eb5217f375412d2cf9ee2d6141316cb838d41336bb98760c21ec1b5a9f85a51333e5dc3ccf73063069fade0bd9976159b0bb4bc1e65695d6fc43c43d791ba504374628bd8dd4524fccba8232e78b0ac18798879c62dc7b8d78c90e116ea08699e2c2aee1854bc1ba6f8f31872fc65cf121e1fa6db06306df8879916b43cc528b75dc6719367c2267b9171be2f65b47b9433c430e28cdd2ee6983866a55d1e764c78b36878698899662943e644d5d3dc9790f15d4fc5742f64f8e49c13dcdd3265dc9790f024c719e6aea7eb68cc8fd4523c5755056b59c09f27eb390f17f33cb6b362da5ec6da2e22ed98438a08f10e32821413f4db43d672de0f7b0e5bcf12d243c70a2e2fe61c5b48dace6cd3f5ac2da799970649bf2d66f8db59c46c8598e0b38df80ca30d7b0e2d6b39a937e788dd45c31cb39170d987bc7328cc88e53f4db43d8310b0709912ac60cc8a160b338c6e8e534c2c4cf43d7756c46c6d8f32ee0953f45696d1c27185748b8db1ee3cccfb864cd6702fe7b9465ed5d0f71be1ee37ca317b12a6899907b8db1e4cc8d17049fad20d11c266569644dd01bcb39e631d691b62d27b8c3a7e648d303c94617b59c17e61c559bd1a6798b399f45c899462ce7baba3925ecbbbfa32662cbb97b19760d99044c718db1eeae8f22f656c56d7f2eee48ae8d32c42d6589c9665c10850b76f44f97b4fcc884b8df18319f306798e32361c6898c197f3dc9fabab6859cfd5d54124aa38b38b39c238c4fd0b1a532e50c7990b1b63dcc29921be5bc3265750b4fc50d671ee788a38bf92f2ce50cb78f13dcdd1a6056ad67b97f27e2d62ac077704bf9ba7192f0bcad6679c215b19e788db1c6384c8a1619e394d343d59)
)
(br 146
(k 8 15 0x11b25e1b637cd9a7e4cc9b8cc9a121a3946f8678df3143dcb399f27e37d431360dd9c6614688c543c978c29beafa961673424dd4b56c48c3946f8f74dc324c888d17f2be396d099130ab4a961a657c3dd37296b78e488d1372965bcc2ad299ab22ce67cbb9331ee4dc3cd595c42dc48ce11c637c7b8c901dd771661773849199e36d0f1be3cc5a4f752c1b68793756c48c1e4b896f09b8bf18a9189b9ee1e59f18ee685bcbd8c71b616e7ba4657da50f33254706d8b743c5dc5b9c637c5a4e189b3cd3f574061d232d2ae9e650caf8574af91a50c5b9c62d257cdf4fc998f72b215d1e1051694f31ee9199151d6d)
(br 126
(br 161
(k 6 13 0x2d224472ac209197719a798f70c138c86ad24cc34c71abe0bbad2d69715856d01e63dcc951d692d634c664b0a821ca37c628e357d75)
(k 9 20 0x38c2dc4d8bf3dc6287b1ba37c59aba059ad667c67db55756706d99735e5dd5d2d2070ada6855d2f6878b49be59d5b16914e2ee43cd3306332574e31beaf8d28912da17738c798df25cda82ee2cc2d6bb97e9185fa161664f85894113e5b9c60c198738cbf18559cf31672166f8bf88f1bf10b162504b708624c53b166daba0b599a12316cb738c5a4539b637d5f02fcf31b6638b692e6dc30679b0e59d5b4fc1693cc8590f1c23755b30a5d52f0e30a757c978f31be282714d29691412de21e3749f0f34355d30a1c631c6fabe9f8f74c443c3ccc69755043955f1772be56d171ee9985dc6cc4faba718df043c6fb3e59c59cf75745dd755053706f8f35a40c31c66f82c99ab496f0d9ad2de9fd1b4d285ec5ecc4bca3dd6930e46cb79a50e334aafb321bd2369f9995c43a660cf70389ba5e42fc6e8cf9ee64a4616d366c18f72ee59c34c6fb3ea08cf8bdb425c4d9864cf72363cd775a46ccd098b2ee9b8374a30e35fce093f0d79ee3cc2d266899122304e30e31be538fa12367c6f838c4db2648c1ba648c128cf717f2d270c919b660c6b1715e5a50a08c91a6694f31be6286cccc9710f2d28cf8bd99f48c9fa8203eb824c8718c35fc264a31c21db1467b8bf15b36cc13743347b848cf3afe1ee45c6fa6ecf86f8f31ee3056d5a41c65b4c19ee3cc470f717e334b68b20bf2c4d29b32be34c9b9a95e4116798dd1a662b8a0359690fa71a4672aba2be5ec14e3144da823246f95f1ba9f96f2d233e0970bf214c49a150424c8d1b5324c38669675a4f308b98a29cdf05b033a7e67c3597e37ce3074cc1b0e6e84aad27b9375750d048c7b9371c6cf92f1be5185754124656cafafe2be1ee38cb6aee12333e4dd930c112a28ccd0f337dad09f2f618a6f8f75c427d0d5a45a4e55d547)
)
(br 182
(k 9 20 0x1470898e30cd1c65f8629ba325471e5625690cd8bc99f5ed6959caf8bdab61e650c6495f246ac8384718dd28645d692b657c69a6643c1ba57d9f2ce56cd08b71360df1e41e4f29e12be6849119233569504167504584669591365f9e62dc638cf2be37457d0f1472b2324b39be9f85dce32fe3c45fc678dd3dc6f8d08c945c342e2abe59c3f21be38c69b3e5ed8738633e624e197b2fea08a0bc257c3343cd9f2263dd6909196b6a466d611a6246665e92e20e0b3e70cc5b7aa095f19b2ee3dd69694312c39c32be50456cc49795a4246cf84e98e2c248969695f551c3dcaf9a50910fa2b46f42f6db8bd98328cedb42e4a823c57519f0c1ac2342585230bfb8661c59d9f5046b4dd96733e0784616b4f31be6857b1eeb4a8eda81ee6488d1ba9191b1b33323dccbad2ac82d671a1e37c44cc190d57c7ba6216e33cb58b485f9468d891a162d248cf11411e259cb49e61362466795f21637c6eb1a17e334588b4878967314f3236374c70518a717e334e32ce31d0f4fd5d)
(br 186
(k 7 16 0x5a451a2ea589985a4d291659c5f8c9314699e62962dc699c60a395f5a49190f52d591ee07bad25bc7999234c91a861ee9b80c71a6c98cd42c879e237c3925c4d0a6e14e38ccbace12eafa8216e3a26dce1abe9895b19f36646caf8628504d0af65bd2314134a699e62be6945197b09f1a657d4138d47048d5f2ce3c8f126e19e45c6f8f11c6bd8698649cd17b3c4c528c3c4a08c918a87a963dd5d043d4b3c40df24569434e5)
(br 194
(k 8 22 0x57c2b4584d88f2b486ecd09712bea085eca35845c431436abeb4a962ce52cb591314b21e6d829d6708617e6bcb4a96798af8708b112aa09c62260f22c49188da2ea599e14b30667c0c5684539e636c5b98359d411676245ed6b18308629c25c678bfa963cabe0970f322e3146d504b10a3724df16b1622746787196e26c3854b2de7b8e48b10b71a68796f22e3dd310718d0abe17712ad0ace67c7ba829baba0588c967c57d992d2a598d01a63850f1eeb59772be9baba4cd590879b621a21a4dcb738c5a4df10d15d2b2b388b13679a7e2d22fe5a54b26269443d3f159434e5)
(k 9 24 0x246af85a5231a65dd432e25e49b8bd9830d28915a49fabea08af8d31232bea18e1322ac8bb867cc19b35fcbb9973dc6f8d997745c5dc6cdc557c31c8d96915b2ee62d7b062a8248c46cbdb4a38c698db17b37422ecf9c209199e5fcc73dddb19f2e262444cd999b2be48d7f17f0f3afecfad21e65a404a89870b3ebf977392d285f95b34abd98b70417f3dc8d8df374504bf19217b504d30bd9871a6798f748c5ec238e118a65c898b719f5dd6928c16148c60d411ba708b70c734caf8b795f62df551cb3838d2339465ccf8b4831d230bf98b2ce7b9ba708708c965c30e7988d9be628c39a6059d9f366b49e646d7b51db515b17f1be3cda536a3dd3116b3921be5c4afa2667c5dd97065c65dbd5ac8b95f44c5a4bfb6667dc536a1c27b864cb5913246698b59c61a630c598a337c33e709eea38cf8df2d659d5b4dc3dc6381c2da9e732ebfad21926995f048d6f42c19e789a6374878e110f38c6bcdf1ee064ade85867a1e38c6f8f75fd375642dc48c1cc499233c43c44b8c936c5fa163743342b2bf9e2374cf0db46c46c9b88f167282244183694911622ceb4a4628cb70c1a462d2b59610919b660d8942ce3059d1b5a45198d37c12331cc39411465a4b398a0e65a50b3cd3f16121e3c40bd96628d892266f8db1ee30619e6e8ad8ed99f5fcd9a8215b51c9b97f5a4ac9c20788de324898bfa366f833ebf91679878a1e628d49312d26cccfabe19f1466cd7b34dc51770a3afe5dcb4b2e43c67c59c62d4719e79848d475fc4daf60a3af6b393734db552d5d)
)
)
)
)
)
)
(br 190
(br 146
(k 9 19 0xbbab616f38638d5f5a43858111a1a256c649812945dce083265bce193a395c10ef1be38cd9a6eb48b88e51c230432472a7ad283960b13e5c4b7b02ac8b48345691e24ea361a538460a661a62be5b4b396b5bcc3828c3d8c11a6ac95f4cd470234b13943149d12f21e1ca26e62aee5bd990c119e13a26c779a23243bc798cf0e648cc521a19e26caf8e31be3bc6d9cab48df90f2ce6b45dd690b16c53d52c246af8d6991564b6a7228e0f6564b4871035bc21c45ec91ad2434b10811c2448ac93928e5148d08d2641e852cb3a8a549ca13928e728c13f45648693909319e48c435592727282447087116272a8a28a37c7296926e4e4fd3142b25a4d130a5c44f45b8bb90f21670a8a19921ea291a0e22a42fc87a8a608f118a4341b68793928e7e94a10b514b883d0cf27219ea298a3e82a100a16cc9711392a428e6b49790b26e3fcdf1de628cc9711451712166f98a3e8628589390fa224408991b4e51910c1216cc85887d3953d06f8f33150d072ace51cfd5d4694c09750bd9375a40b136e65c8d2b2878df1de4dce50ee9d95a57552c0f352d692eab38b3a723f42d22b23844c9ca369a52ea2353d2e22960e5604e48d6aeaac97151db5)
(br 162
(k 9 25 0x2c8791a24e5672b25b8ac91b38429659d990f24e4a91852b21be4e4a9264384ad16719b037c3da8e2b2bb87face358ac9a63de384ac9771de4fb821de1dea59468d87091314611728e44d5b1410e638479470c2ab39beb5837d672b25b8166c28a937467844c5998359ca587337c59ce693e14752ceb4bc0bf7046d152664b39591850b21446982a2dcf30971d62363843d8b70540da708eb3cc210d121e1be13eac8b121e3688d08d374c11cd3821be368e11a20bf38664c698d1705592b40b11c23ccdf1a6b39594e4c506795230a344548ad96d6443c91218246c59c16664cff22e3ac67a5e30433d1b5ec19e30cdf2365bd6d704234568991674e4d32b22293d00a9be6944b86e8c517ee09e935a10f2642a42fc59889264db16928230a3823c8e09526e94a2c436c36cdd3046485a4599be1c137cdd21e62ace14605461cbba1634c18651dbf1a65bc6f90f08138458858982e082a4dd1623844d8817a45bcb38e11c9342cd843ca52c443d776141cc5ed673155b3f418256851c392bd99959cb595b216564df1171a6778f11521223c477959344c527aba83bc51d9b5ac2a46288b9a66b57515942c1de59c569a62b664cb58469528786d8a31be2a4dd3f41c3226bd96f1b643d6706f9753154b2b242d2f1131a63846d8e314b1e27f9594e4e5)
(k 9 21 0xbf8b0937604a093339219a9c8b496d1692daac870856879314359312da0a39e64bce495aac8bd9592da9c99ada812437c798c12ee2f667cbb8cd295470bba8eb095f5a428e5ed612be56d331932ee56c668c12665bcafa6e4e5a5035a778eb1ba64c91a8e43d690dd5bc9995f0978cd5a428e67cc5ad261cc08a391b1ba9894a5bc6ed330b4a8e5c5610db57da50315475a43156f2ce57cb0a6e4e405921a1d75dcc099f2f6529715a499a8e0cfaf660d472662056705dccfb2638d692c29b9396d4fd15f2b2584bd84cd5b6947eb0a0bbad25044bca0ae22d237cc551c2d2778df6b419f51cad83d8f352c6993937d0d5d427cb79c52be1be1e62fcb7982585a52721692c252cad3922b29c83446921627c288a111ad285dda132259c4e456b32ba99a9e816915a8583c4898ad5a4c496f57c2dc85ab297a7a1691d644d2f51c9986296f15236d4b1f50d498b36657ccfb125853d0f131231222e59caf9974354b0618b5c166245fa7aad8558c9b3ea3ad214a56c33e64d2f5a55913d12f2160e23150d5a469aea6f8bd9b133e3acc18b09671672262ce1beaf9fe3ac34cdb4354b15f1a664cb78af997434ba933565390246b392f19367c48cc55a43a661aee62d473f4e5)
)
)
(br 82
(br 162
(k 9 16 0xd999e0ee4f4cb9fe19e3cd175dc1e2719330725a166d8359c3326a4e895b2366ea82146494728f119b0f14023243cb067daf21390a91c2b39ca3f5911871e25e58d0ef1911ca878f10815910f228464aeeb39415d424abb9835bc43c66ccc8979a937a665873743bcf103f4bb8c143dd127a3c5a5060d673744e8b15043c4cc9415d430e37c78b0a43d8d28e1e11e2b39a55e56b06ccfd1823446eb820fd4bce51c11ca6f47eb361fe3cc718da92507dbce65dc164c374728e31e67883444a9ba2b4274c98a11433fcb390f3142b4e552c3049e975382102d09fd1a225e72a8ebb8cf9c11021fa38cd9b322b6c2a822de67cc99b713d2ea44c31cff33ec38c98998a32268796f65c5d4b79130be43d170c70a0b32628c119234a64cdd10217e184951a2395475ad69050c6fad2234fb10b43c42cf10f14e43c49caea15a6444e8b72640ee9784c87d9862ee8b821599325431391b316750ccfa5e0558774bc6b2dc28d47008839214ad384dd0ab19207095a368951ba5083cccd99762c89ace1ba344b731413f0d6b496f21e569394f42863bc85ad21e419ecc98532443d911c21c621e51cb79de2043227092a4689d49559)
(br 146
(k 9 23 0x7faee68426ea5b12ad96b32250c1d63ec7984e9be628978f318a5dd431de37619a36cc497738c3c43346d06da463ed0d1a20db4359112a2eeb3a86286978669774cc62cbba6e04fb12cb9672eea584288f1773041c636d0f192689e90e31a2408c59b31b6344951bf192c2a7aaf861dbf2164bc2c44a8fd27a3458918736665c4f53733eb5ab6b48af96b30abc857cb3864969614cc9434f41a2bb86a55f2ee9e87d52d75037aad9c2664669751a25bd4b2bea385d4b397750c999371673ea4bd5b5c41de21eaf843ce31d63dc6fa6e1d63cd2f06fa5e57c8d8ef1ee48d435a4a386f83ae1d3d27341edbd302708bb8f71be65d431de0cf21e30d9728e5dd5f064a1abca960df98b30642d9f18e708c593d3263cca39831c2778c18302c5b82709973ad6f1812ce1691b666ae214b5a4d130a9980ef4dd71342b486f94232575564342625e1306644322f08a11e22b6ccaf227a3c5850b3b2268575181033c85aee708df4dc382708df57c66486837ca10df345c11622359156539)
(br 186
(k 7 19 0x34a59c14138d771a52825bd83664324608b494109892357cb38a3ab66d850c9e89f216af97728259cad9c63666fb3212351caf95b0b083b1462b4cd50451cde95b37d710af9b65a46fb0a7e8f11411b32e256c9b9433166f4c29be628c892321e4dcad89b90f0b790f296bb99b17757d912d69e80fd6dd914f4c1b9a0c337cc98970fd16e42cb09771b32ee7355f4f42be7da8652d691e272959)
(k 9 20 0xaf9312ceb48df9b730e5ac5b9b32eeb084fd614e41ba4fd612624dcbc850c5b8e15a4b0ab20711a2a18c12264cc4ccbd96f1894fd612f25c49893727227e4e5416943cc9c85c56927ea18e1322da8798faace1ee192afa9625e52cc4ad22969893715f5c43d23c9794e43126e8c50518df3844c8ad16e0e23ac6f98a3c939162a08ad97f05a4bf1ba0e2649c21136f44e98aa586e8c918a9f86ea72acb0a868a38a183cc70bba0e116e86b421434359b51d690e1504c6870b1204bcdf1d67088592f26e50c8799ab48664ad1434348d992ac87a4bb9376441a2bbad2325610df10f2dc795430cf05b95f624cd9772c250d6930450cb089d324a08b495b3842b67a4c11c2c08302805475a4a190f1b32ee4bd5f169644a098d0d121e17e2049b95f1a243c8556443c86ac266b4a0758e15a5772de644c198d07d1c2505891695ac36c778eb0c3089664cd19932470abe0e126e3426483ad773366250d19b3122c88114125433464b32b4b6a2865dcc494728227e505b5584fd0db1c256c57dc128e32268999085382ac98910f584868664acad252c5ecb4ac2dab8a12f37c5481e64bc4eab657d690649e6a59c23026093903bd8126e625692be7eb0a2c2634c298328e0be25e0511764dd3f42d6128ec881433ed3f64469477ade2fd5909f9391390db584fb6455f064d592ce57cb0a5e3f50f2962de0c8aee5bd3f584a5b9a15f1562fd890878ab1f6af885ab251d2f13719a2fc2fc715ac38c4295928e5b86187d8b71c22fd2f2b416e978878b71be85ac217e43c31c6196f1be4dd5f09fa16b0838cb397ea39fa19a16214b1c47e8ef30c7090b1be36c2be3998e2ecfb50d693953d)
)
)
)
(br 70
(br 162
(k 9 22 0x60c187296ccaeeae87f8bf0dd24a64ad214b19956cc898d2da6d5776cc30664c79864cd99ff038ae9253263f479ba62042ba3cd4b27a678c39914fc7baeed08306d0a0d18343d5d2d2858684b319259cbc96d4bc7a4216d0aba36e59c84c85b826c4205e95dd9b0adad259ccd98716715b5a4c3b8222e2ee2ee5fd6934a19b19b2eed297b2626a5d73421a56fdcb8955d20d6341bd804d2b32704d0a0d24ab6bd2b583141caf492a322684dd0e10f492a6e86e9cb068bb95d34264ad234c1e11ba32577336d09990bb98a3745dc72c1ab48cc8e51dec88494e525ebca96a38a596b16b3942b64fcb3a1e6845ecbca9613d16ebb96717735e52d790cc9a55dc9f97b2fed999b3521923066293d6845fc59c9eb4230e795995ac1ca4954b51e2557456d9106093924a8355d635d1021591704704d08f29993423426a4858949caba1990da104855a42b69c96925e4a83b21b4d09be19e30644cdf2dc60cd08bd97770427d3f46c1ded08b74e456aba336684368955a4c50c316912a307069c20c19a157625324c89faa081b45dcbfaba16e30497869a864a9ba3221beb49433940ff0f6bb92f52cc55640e89ba314788c952d772ce62c0cf102bbb32d285dc5893d11427d5924a1be3acc50e093e1de628411624f40c92c49eb323046e9fa368384fd2041fa7088b8e13749502fe6f8fd51d0097775c2755912a2d62dcac9620911c26283a72ad22ce4bcd9862a96296a38cd8699675dc5a489ad62c4e52b2bc86955924ac685dd9916270492adaee82dcc507797721e5fcc517f3954b14719e324bba7e042a8e648e107792f5ec4f9431c2254c504083716e37d7f28672ad217b3147e8629875a45a4e10ad3c428e609c62d251c7f9ca34d670bb8f71833c5a13521ca51d695bc3f5910ad19e2ee5f8a19a625eb783857f28662cb798a495591690a38eb19e5b99321e0ee34c7091733eb38b4b32da9255b5ad)
(br 114
(k 8 17 0x6ccc89a157cec8d99a1312ad867ccf2663ac1224cd6f2864e5a556460437dd70c52146856f1b3067b2259c97abe9f830c629fe27e9190b2b2a18408878b11bc3ac719262ce91a96b485dc4ea0d2f21623156935a9285a49b95f0dd2fc698ef37c918b59a135a1d913a75a46246afa4a0b126e38c2c5232fc6e8b71a67ea8e26e3bc0b7374eb14659d594e42d248c9c9622ac26e58492889246e190f33421e38cb4a4a37c9c9591d6678bf4fc9887f8cf0cf1667097b1472be48c37659d0f1a64dc564ef1be6188795f2f25a4719231be67a4a1474957f0d99fe5ec3fc8bb06b0a96ae8a193326e0928ff2de668bf4fc7e9315758d)
(br 98
(k 8 15 0x25ebb9832e227e50c805415a433cc103fcdf2263ac67ad24cc325596d428e26e48ceb1a63bd6f037c4eb02e68c952c38469a6616b2deac9432962be6245f9372b21e6a59be296564919d610d3ac9f87892352ccf5a44fc9983fc649be33d5b2b216f34a9198126605464a8eb68b68af97912a919a116e1be4cc758ef5653949460ca38685472964fcf327227230644cdf1a6385a520d3b21a96b46683cc3c4df6b4384bb8d31e45ec8799ad096614b272384eb3bc37cb78f11d633cc12d21231a637c4f8ef44aa38f09770bb886c1a9638652d59272da82dcb49de1e6758918b31393ac3bc799596b4e127e4aa4aae8978ada7250c5a4ac933272da860ccf91351c9f85ad3756428e1464fc39ac26f82dc5f9fe6080c4a5a8e60ca0a364e5b5574dd)
(br 66
(k 8 22 0x2ba34c1422c4269a1574b886f95f286b499212326e7f867a1e17b46c859be1c233cf714b2d279843ccf2462ccd31e228e3fc708f3216778408146679023dc5d9361763b87983120c47833cdf2cc1025e4b4966564419c605d9922dd3f3bc28c42ce31764589194e2c80c4b890b2eeae9391715a420c38c8b565b50708f71be249330d31fc1666fad23bc5a4ac95d38c6446d0e129c1d05a4a595f33c589be0d225c609de148384a70b726c5f87f8678bb26c3847990b1be5f90210b1e63849b27c4133421e5886855d2da5f85753733c2c4c143414211c5489f10b3bcc902853f216778f13349d)
(k 9 21 0x10217e1e8a90664af95b5a4b08778f30e122e27e798ef19c478b7574fd08796e38c3f55d1862499a3c438c9b89b8e317e3ec7b8778fb3cd3d1e23acc113708d9860e27088d9fea39311395643353f3745a451c9f83fc9f98227ce35746982a4499231a67e9c28685892313d0a95746982a10f0df13d2ced0a6e4fd5d15f2b650d6932402aae95b1c66083c248d473062ee9f9371e28955d1a51e2b89390252e2b4850ce31a63bc1ec75c778c913e3e88aac8ac89310278479856449881115990df19e3cc78ae22dc2960bf5a4ef14b3cc4f4f122433c5b9ee38c918778f71e624c678b49831ee3f4df1c622bae17626c4487f8c308a718cf1ee3c47083dd371fe324df1231e2798b727c2967989f95f29614b684dfad2778cf15f1693bc799e2b78788f31c62a47786f96669bea06490b3bc5998227e52c0f41b9831862cc3f17e6f85f94b16937cf309b9be3c44fcef28c1127796e10b1862dca38f33bc59848cf33856f06f9662dc798ef34c1533428e56cbf15228e57cb59a604496b43ce10ac94338d0b0e32b248c479fe2967b89f9de4bc0f73855d1de1deb49711a67989f8971365b99a3c4272919620c34dc5f94b05138c7d8f71e23acc125419e30cdf1c65bc17e59c449832be52cd08d319eae8142faabaac9c215d2d25644f8d32966f87e9d9384c94341233ac4f9920858f316e3bad227c2b6b893d28652c52d5f034902519be3c4cd27525)
)
)
)
)
(br 214
(br 22
(k 8 19 0x36cfb21e2fd693c2254588a195a14b284a09c234464843c5f8a1214cd27a1775849e9fa1c22d2c29c516214b2822c58528466817eb49beba8c91b50b1192192da9be34c3bc6faea2c2c29fa6283eca090b36a23c5699f324c2819233c688bf51d69030c7998328e4f8b116e324df1a6b3959059ace7098a114564598d1255450508d12143847e575079aee4fc3bc9fb064e55d1cd51c51d71062cd09c22be30491b821972eee08e1734a106f8e133c6097532433ca398b645593343e803cca114e34d47574a1a4643c2ee3ac85aba9b8baabe64806d67c9b9392855d334112afb227e8ba8c0ab24fccc85656d324a28af94578418248ccd192e68f1315250614fd314dd)
(br 34
(k 8 16 0x508d2249be254da8c115d0c31beb48dd09f99f306ae92f324fd1f536a8681a4fd1822846881a43c8911fa2c4df1de62837cc53eaaeaea06f9025b40e2ec982345691322c4850306a593f124df1e62b426415aa5941384588b08cf1b63cc9c8a13048503246998aa59395d432457d693f58527a175302ac866a724fca395d19e4f41774fc9b89b8bf51d5d28657c24643c3bd370ef1be43d4b1c2ae8878c7564cd21a1fa4343e8a1314c905ecbb90f3355d15f09189b8bf3f547296314afaba648bb8b14f5e10c09475b44a97127a5647eb2292838643d594f450c678d119a3141a22487110a14351c5fcc4abe564b10a18e33ec878bf0bf16650ce12b53d0a385f90a274b121a13d28e6195a314fd06790b32ebf82acc31c6c4830cad18a7eabab48af97b1a61325a4df18a1867e961374e508785f8c299136c75a7e42cba8b39c21922b44a90f304fd1c307e9432c44e87d90f1c20a46795a5bd6939545)
(k 9 19 0x1593124c8598db1324e4c11422b41c8811624f43743244aac27e8764691fa2c42895d07e4b6ad24282043cc0a7e851162668879a23c464aea16e43c564a5850c718b73ec87a7a568cd0569023457507d9beae8a19233f42962dc1a27d89726e6fa7a2f651c4fc42aba614fd2ea5882865fc9897757d692b219a13917e6195aae9753c41437747e90d5a4162e0ab25859101cd8911209916e6399f2f61ec61a723f4b0aba1592650d374e50285592f21f4b88574ee9713c4ac9911dd3241d06d3424dc9c8684c9afe5dd59322177182acb0213f575717041de878a19e2b699a05c5234fcbb9471774dd5d2861b64f453abe0518e348c5dd375745dc9fabe6681421d6b78fa2555d304fd1592f219a789ca9281462da2ccb49772f63dcb7aba1ee67d67169614858c39914944e9927e82eea192f1f643c7ead23c4e551437cda8c12c248c2461ba37d4726e4fd5d3f41e2bd8dd2c23f4e50f31628684e9c91623947eb0a2ba0d2509792e25b412648c33d3f26eae9433c52505882ac5f96f5ed7f574060ababdc0e28ecface1423949d0d109d1e65993f15d33c504b15b43f5852b2a283746787e9caae9850ae8fd5ed4521a1c831ca10f221458857c1f44a9b518237547296ae9e514739416750459c6fad242c78aba27434458adaa28a2b0a079aba5b4f14957b0798cd1ba7e8e5078aba5e4b69710e5784cca4a615231441e2374569662b234c24a5a4a2aba1657b3bc494d10d31ba2750d324c5)
)
)
(br 34
(br 250
(k 9 21 0xcf95927250426452ca08a0b8a708b114b3050d064a7e7e87e8dd2c23846087e87e8f3334609695740b7aba565c533468a7a0ac8fb574ee9ba5a49eb0a4a9b509b96b2866482b2e09421372e25bcb6ab230e9f94b5a42d23e8a130454838d5f0bcabaa397133c61cc18a94f4cd0a143427e4f442c79ad2304cd0a1434950a11c22d21692c41be3bd6921e6490a1594e42eeacad2508a93346643bc678f35c4548fa0ac95b1e650d691c26692a2d29e867c4fc6fabeb49faee82868593f5a461852c9f96b5a4649b618730666a7a2d67d84d8ef21657cc48b10da244df1fa1fa27ceb03dcbba964fc56cac943715693449d4945b4402684d9ab252d69272296678408c1162494fd0c12b49eaea38a5a41443c86685f9beb48fb0df296678868799231a2b49ed2c43345b49c9231b4e10688eb274c94946e8b4819a4bc58b823ed6d0df28e3ad69714fd09b939296ac8b138a7b4d283d1612727eb0a3321a637cfd5d4c50272e0ab252cbaa7a1a55647e866a7a288ac9611fae2866aba0c495937c4887d0b398624c3ec599932867095a0e12b44099a9e98d097ab26241c20a4ad1229ea1a06f8c71a2588c52743e93d19e0852c44092333410a688c531286a4a0fd2b44dc50cc9ade33ec382b4e31c2c4a7a2f213767d6f31261d257156906f8fd312ae9dd374e5)
(br 226
(k 9 22 0x16106196b2647088f2363cc0d2282479fa5843ae5fcfd3cccd0dd17e60aba1613341372047099a7e8709521c44c8d14f413733c284c31832b2649be304708b68609ba6942842c871504374791620b0aba8b89726e43cc94343cca393f1be3ac2c4d31ba27e4bc8b94326e649fa62830d1b18231413a3ac609ba0f2a0a1a0508a937c609ba3698d062a7e7e93d6143241f4688c096d2b25a45ac6f9833cc3dc7b2846449c8793b25482883bc9b2c4c1334342508c14341a2588a921a1821c4a13145749e86086a4c4aba3a2ac97f25e2ba9e8a2d29910ac902314688c15a409223c9799a3144c8f24a84dcbdaba644216ac9895a5b549406dad24c4709fa668a908d99a6e9391821692c25649899a9e857d9910d1832b25a49f9331594e59b10d272725890415042752f12a6e8649393f45a4d0a7ac296d36a4284fc989695ac5e4cf8e0b22ad8aeb0615b504bca8e19243cc11c1022e3dc770c2b587b91366c7db0e11351c7bafe2fe9f8619a1336c1aba2f6a59910bf3221fa3ca44d6b66c17f2848999351d2f0979c13854115d1a264ad207fa82304d0ad65bc9cb1a28634d593743ec64cd499234cc190f28e6453d09528e275255145146349b82ccaf90a1de42c709be1c4b0a7a18612e2fc87a5e5686394b50c1862edb333e57409d054c32b4629fa1bf2166f8fd0e20743e8ad51406882a5646d19a5887d112275255a41a20a8fd0d1152c681244dd6937ca199a49486b4a1be04caf65a4df574634619fa4bc3f450d592d24bd45374e5)
(k 9 20 0x1fa1326e8f31c2304054d28a12b234c568e12822c41b4274dd0ac8da649413da6945898a1922d2629393f436c956140ad37eac9895a4d29ca6d41373f4ac9612047088d9a204d0215592c44790d6d4668c4870a5e50c4095a3f5690cd694e515f21ac2a7a0859c657d99152102304588778df314c29fa05f82c4df0df2b466abeb4a7a1fa4cd470df52c57d3909918a335a52b272aea1d9182395a52964344e9910df3665dcc398b2460609c63dc6f87ba866689d56464cc2ab61596fc1c63cccd5dc4e86db12a583cca1aee1bf62cbb92f57c4bd5b4fd691672d60dfb166cd5f04b9c6bb8afa96b498930a1771ee668955653d1a515f312565914e525028656c99ad2668c89a136eba89d494a08dd5b4392132304f29124fce08e0833dc1326a090f30e6656d1af187186b58db1c2c68e08c11be4bd4b0cc9857941c24293f1824aad204a9c15a41eebb97f52d431672ee69ab26e93d04493f3826e82ec5acb13845dca398532461436982b486156916b3fa614c95e4192cc8955d4fd14309d1ba16b134928564df32652c6d2c56939545)
)
)
(k 8 16 0x2babda823f42d227d3d25e57c9b992304788584b72363069c8c3034ad2564b08e11829e86091b1614e4619416143ea124cd132764508b09ba3050d254da870845c2cc9f992ae867d8716eb49795ac978aeb0617e5e547087a724bca1991050c7138569375450cf87938437c6d8810a11020744480fc564a31e6509913841501d0f30ef302618d2181695d10db4bc28479a160c321627c79ab648ce1254cd0c09e1366ae9790db13f57cb88815a4c89fa32436c4a83c45f90213f3bc7892a2c4cd1d62ba2fc8585f96248cd10b49af10250841087344c92742d25c4a194b2b26d40a9921b63acc112a3ea4a34a0da384a12b232412a2b22b28699912a144a11b43e89d0bc96d1b4d29c20d10a24e992928dd051cd30a2374504c90a1a5e60cbfabe5a56d3f437450857d412147e895614c5)
)
)
)
)
)
)
)
(br 154
(k 9 20 0x3222d6494758cf26e3c4be8bfada0d35ad7953c53d430c59fa49472cd69232eea191326eaf93d0e79a537a4f4b595f49479862d375fcbaab22ce2cc6f83f4bd87e8e17d4a10bbb265ad7d1b51fa5dc4e8c5325373360be9b330e304df18e37a758469a6628e53c43ad5f1230ad1bf39648cc197749435a59d8712a304fd64c2f27e8f11231e29290b7144dc1673f4cfb2633e3f58b704314728fd6a43accdadac486093719e57cbb9235fd4f12314f1a62745ecc5284246799372ea5acc91e2ac818215a70a6e5085acbaa6e274c93360d3394f14f55d03be4946d8ab18ac99c508588d39462b125fc788c953d5d18226e70cc199b2b29ea1e0e122ebb85dcc98d31c25b8ab24a1933f4929b642c79a9e5ac15a7d9bd21eac833e75abea3a661f638c61cdb1823ac628ef1be2ce1b61915f56b43c7d9870cf1d63056d2de3425dd5f53c39448c878c12be2eec895a6f42b4da9916346290d5653913901ca3daee614c39a15e4799bd3120608ad186799250f36fcba860b12a39774f4868928609e633e4c4ba9bebeace0c99432ea64a1a5f5710728ef2b46f90d1431bebf8d0923494c29710c921a37d751755f55f04e830d2513a304baaee3bc9b9176b445c9b97718a2345a8c9435590cf18229ebd8a79d60608ab64c6f99e384618cb8f17141c63846d8cf43c43c709235edcf49451c2be6f9475eccf8c921ebf8314cbace45c314c4b3e71433d7f0cf1669286fd6724a189314d086fa4aa39175ec19e3fcc53acf30c1b2e32eb38a3afe0b1394568a143d755754b)
(br 146
(br 82
(k 8 18 0x7e6f45acafb0a5c48698d0858af90b2d2e08da2b2b885849e9c62165f95259c4e4b4a1a2d27eafa03adc1564ba98d27a3687793d6141f49521a2d25d4fd28411e2b4428bf37c7191a2ee5ac64459db56644a8da95212f2165dd4f12f12f4fd6127250c9eb1a0b5b22cc9715d4cd03c8389851fa2342c50d304e32d467c568fd2722be73459d833122d49cb1a1fa56c869473327057d10d023cc9b8233cb398b1b486afa335590a39594dc5498d12a2b2645852fa1c11b44a98519aa5a7a708508fd10d2960f22c4ba81e4c31fe9b851d4b15b4dc8597e6f90f18e3da7049c9c2be98a14326e2b4bcb1a5f4f1)
(br 70
(k 9 19 0x2cd6d33c568a11522c44a8bb13a09510a434858ad38c779823f4434558b72163f4b914f1e22d23ad4b10d5645898a1ad29eb695f051d6d2be6785496213d574a794342c27cc309514329e918f114352cf338c5b8a390b15f3fc3fd690215b33a26b5372dc3fca192e18728e7f89364c9f8a59e67799a0eb51c32257c9b8684d9b124f54b51cc30fb29627abe8628ab1e2a39e642c27eae95b25e5a49e94318325e2f63ad474dc34256cb4a6e4355f15f2867d9fe2f621433c288608cf27cc50778f752c0a8ff3355913d0e318633d372dcdf14b0cd1325bc5bac25e468430c669a1694e69b53ea5f56907b18619e42c7f99a27433cbe95a0ff11e5bce0afa588be932435592ba3425a4b08b394f4e5890265592c2d68fd0991b518ab49a1574853941ee6795b2ce5dc3125ac951ca1ee4f8adabe18a3347299e4987d4c49a92faa5859a6ea38634e513d31a4a8a393f27aae9fe0fd1ad3345918d2547295d48c574b6851d5d2c228e9e9fa3940c32c47118d254b507f9472d6ae97d15d5649c8af96b2fa51d6d31419c4dc38cadabe7f8aea461cd574b6a8e5acac99a0a31263fd7724631248c618934dc3146693d16a6d4b692351ccf1b42be4353f26651c1872cea59371fe1e4a398aae93904dc97b5a694c5564434ac86b55d3149527a13f272878ae959272918ac9a92f2794a393d52ccd1793ca254b693d2b256b420953342289f9ca099ab2d68fd2fa63452cbe9374f415a91adab785187912a15b2ba9b94b1e66684999e4f91270816d2bab394f3ccdf2164dc4dd0f1932962dc8796b2de4f49b86f8f351ccf1471592faad93325c14b38c5f94351c9b8728e342c87a4615d32646ca1a8e27c8785a8c510e5bc9e99e2dc152a39e675833c91a8e37c8790b2ccd3)
(br 58
(k 8 17 0x508da030c859429198e272878918ae858a8e50c25539284d305b9429e9fa16243485037c9b9c63bc0ef1c641a1e2acc716e2ce434c89a65885f4449860df26e1d6538ef30c652a4e501a4919862dc42942194ad0b11321121ac278a59666187b83b8da3945185b93f2969e8ad3843ac918b3059a1630ce534cb503bcc3394508950b48e32461ecc32b45a82b49198636cd33c40ada7a53ca5854ace879b62d46f89e90d34cb913721e10b2c4c71be52c27e2b4ff3c47785fcb48e530ceb14716915a788b73cc0bfa96ae96d26e5083b90f07abe8e534a07f8eb5f4568f31b4b53843cc8593721e1e6758b334cc50b4986314588ab16e42c31c6183696a2e4428ff10f2542ba7886516a254ad38c51c8793d36cc1)
(br 190
(k 9 19 0x25c5f8ef16b0a9194e31fa28e4dc3acd31562dc7f852ca110f29634ceb33cc51b627a3f4724de9372724f4a939415d2ea4bccf1fe6293d07298a4e9e20a90a3037a964dc6d05a3f43e9be0da4344b8fd1de3c4d331451c718f71e25a86502d0a5ad256448caface272868da3f46281696a72878836d2312e1b4e516a4e962169284548ab1fe33c7285a46794f314f11b60b31866f8eb1fa36cc1037d5b1de304678da43417e34c6d21a728b49fa1be3e81b4e5274b11141866b4858b71a633cc51ca15b1826b4698c70f31be6798a2d44e85646d1122742747e91e2463fd670a594f5a4ae98a7283144e92316aa39330609be9bae25899914429e27a33c5c8ca1522e44e9560b730c57c5499e4b82ce3696209e569a60b330c6985999e5a9ca0e51fe568728bf2745b4b53c46093213927a2c4650ff2b651c28d770f31ec7049ea161de61826ead9866f83dd2326e43c8699e21e0f32fc3592330c4f50b14627cd32b41b4678e509b97728c52ccf2842843490f19e2ccad3143da2c25b4af96f33c4cc28cb7a6e52dc11b452c9b87b8b16b53d13d7a414b1b55906d4e599052d3d14b584710a3164e52d4e1)
(br 34
(k 8 19 0x37cd6b826255d03126fe15704d6aba709fd15926e51c58af24e44dd8d19734267cd6ada4f44c8182f29c13344a8e098a3942da394acc2ae2819ab0b5a4e4ac93d38435a728c1265a51ad2da4f4ac82c5ad3945b4ac8f68a3b5a5646d0e15dccd6443342ce668ad6b448c314bc8a5b7e4f8a393715a618342668ad27c57c918ff4dc13e878eb4fdad0668ad51ca79a635ac4aba4f4f105c4af99a3147289d1fae09b115d7f4b68d0b0e13727eae85c4d7a9e57d8d2da58ad236651cdb9a93222741b437cb599a2745c95227e132d2ae2614392564e109f93733c5c99a2544e8668e51a62b4f113727eb4aba1435a49b93928e574fd1612b24f41a630c3487119e708e088799e2e4cd12a19a1fe51d6d3149e9421a5334ae86f8c52e49e8f22c25642beb69593349e8668b139457cbb9fac882b5c136a5e42be704cd2863ec56ada4f4f16b5f5)
(br 22
(k 9 20 0xad284b485086515927ad28afb221cd705691fa668609ad3c40cf1d6305ad1751b44a9692847898a3942d23c55d09796b53d8d2da39a6443c8ae9e2d685b4ae9891b633d3f0e51e2bb95b0a194b67cd8ad2af87e8718e52d43c87d97930a5b44dd8d5a40923f8d33c5232c41ad694cd13a16d1823c5ad314314e50d486d0fac48c89fa334628b8ada19a3f44a8669592d47287913d3c4c8b5a588a218e3ac6945a9ca0c31ca0e27f95a2745a9e23049909501a648ccd15aae9bd734c698527219e635792da4f4a104a88515ad69850eb19e6f5592da2969eb220951ca12a48d593343150d2da4f5a518732e27e584a7b5a51c06d12ad6ab21ad1e5613347e8ad2d4e10b50f22842d4e295d3c4254c11cd2d215d13a2b42ce5dca16b5c11fa668d68c13c47287898a348608e5010ad6b4a668e50b69423c47298a3482d4c11ca858a20858895746d0ae942322429b56b42fe28c146ae9864bccd27a4a8c89ca2b45b4c50508590a26156d1bd15aac96a708a38326ae98d27a9bbc226ee68508b53ec4f4b69e239a61459c9e9596b54b0e12724f4b6b222864fc7b9370a2b489c96d2963822d49c96d7842d5cd1433c41b767ca5b82784d8ad29196306885816634dc157430e4dcbb9a5284448fd6b44a93d334304328952b42da2b478b5a5c44a98a12a314e50608c567cc897106d0ef2e24e4cd06d3f5ad0fd6144e8216c98ac8b90cae296b3347eaba071574d69ca2549e9620b8b4a668f113a1423c4b498a3945b4628cd13f182394314b699e42cac8db6b4b114414b36664cc5ab2d69852c23f41c52162ccc18da51cb5097abe628ad5b44fc568ac8bc94f335c512a1e55d0ad4f4e106d05ab5a574e50a58e0b5aae96d3c43f4c1265f5)
(k 7 15 0x10a1c43e8950da2e41121b4e51e61ecb53221592ee5c4b6afe2e4628f20895749e9e22b2382564a32be33c1a6508b112ae68758d0b9a33cc50c50cd30a508896942eee09612da57d911cd2ba434c11ca1ca254b693d3c4690799590c31deb68fd0b716634ccf33437c758b318633cc51ca2ba27a574609fa334ac8142268678faae8fd31438c858ef5b4b11442b251ca5861ace19e644ad31a3f4ae9ca19e39434cad3c41fa5a8db30499)
)
)
)
)
)
)
(br 158
(br 194
(k 6 12 0x26e59ce09d31e618630e45c77ad230e5dcf126e79461d675ac15a5b8e11de2ee6fc5dda53361f6375914e41c230477bdab491b564036cb35ac853248681cab597f7b4bb9751d55d0bfa725d54b)
(k 9 19 0x624324c483fce135a3746d2d430c5892ab491b152664434434d697f2d46241a6a396a16a4e57d59c3cc50d892fe46d7752c25427e4a96a21e59c59d7d4e45fc50c69acef6ab25b467c37451cb39171a63064f9e62dc1674fda96243264f8c4ad22dd771a90c41c24692a1c22726e88a19e3224dce14bdad584ae8625c11e23062de5a4b09561321c2b48f14bc2d2b38b4a964e4978b396f316ac85a47eaceae850d2f09942c6eac2fab5a2de4fc8794b10f3ca21e7e8faac2b487e8996441f52b2584996b4dd097b627887e837c97993272faab621651d617345847e8186225f5264dd1e2ae8ea1fa1fac88758fd4e48794b1590fd0b72a5bd3742b4d08c196b28e794a19fa634225615a42eead943296216b0899734a517b3ea67cb084bd892d67946c5615a4b78ac96b4e57d04c9df0e11329786a5891676c49c850d2f216b0bead6843d9b26e644a58dead2132e694a2b65a4b79395f6050be8bb8c325e7e86eb12b4837d8952c9c89cab21fe2644fca1a5e1914fcac97d42d610374dd9836b4fd2c2aeb6a728c49471bb0cd9b35fd4707757b56cc5b12b48c48f11d32b62956946c3823cc3351b56d7d04f8cf4dd390c391b56c6a5892fe4fd7719b32217d1fec497756d6f19109f91b6dc09c91ecd9772fa729d17055b5ac56d6d085182374c48c950c3ba5ed6b1435dcbe860b120699923047096a28662cc49bad683ec899434bc1f650d772d65f50b3943a2cf93f0bda7e43cb4b125f50d58446c2b673ca19ba5ac5f4e54e4272cb98b16a6b4c119f12e51c608dd09fa161a6709cab0ab2d2816a5dcb59673223c4be96f3955b0e551ca581773f497a1e21e9cab617d56d6f1475b4a186f90f2ce5dcb7a96cc8684a59890df25ebeab6584a1a1a18e43cb58e18a933e43cb68ea043cd31d4c93f4868e557575)
)
(br 126
(k 9 17 0x16abe98d1eb2cec2818a2d57d3247298564c1d66485c4ad23679b86b495f3060624a510a254bf0e348d691a61a66155d0b496f294728b59716146155d36c5750b4c418a18a59dad1b52ceb88b39cab48d296118957c1de3ac6e8758f32d5ad5a56d0a92e21e65a56d46c3746f8d33ba0dd64d7d0dd1a6e28bf9892ce5ac6995f0638a936c6f8e31866e85e4c596764ce7875afe919caae87297d0bf8e548d5d2be46d7551c2c27157d0af8db58479b0a1e666caf8691c242d6d0b89672c22957d0eb3424c55f1312be5fd7551c61cbbab69981c6b496f5f4c295d0508c55a459c5dce51eeae9a50df1c6baa8e9b83166d4e51771ca3f86e97761c97afa5b438a7d43f92f5ad8506e8b571491859cc8aee4bcd08c39797158556d3916107355f5a4b0b4a6d4e2832634c619d6374708b21926950d2e235a3349782d2c38c757c8b86ea8ee298a169064ad2a39236b4b8b6ab68bb82de778e323642c6fa62af9235d543)
(k 9 19 0x26e19230ca3afe38233c7f8a317ec48a794710a8db8a30651cbe98733e0a327e6f8b7715610b082a58316628c4ab8a7f9821d10d346d5f2ee64c30cbb831d9b2ee9fad641a7156161453c57d3312f0eb4cd6116f56c53cad875abe9c8af90f2469f83755f2c2325910c92465a4d09716d425ea795b12f50c2d5610af98a9cb4a071abea593727e13f29e64c42969564bb9e62be2f65c49fb8a09fb8aac96d384608a59b69782dd716c44bc5dccda7e32625ccdab23263dc644cf99b25eafa96b08b09a13d21ad36666cbb9ba2c5594e5850854c4ad24e4b08b099a5285a48bac25b4e1073456b8a2d2c4939182529ad6d4272584b71522d2284c1056a7e70b0a061982718451a61612dcc49ba5ab1a1611ee65d4b0a5ac2999370870d25645ed6f2c252caf8b94e432e6c421c978df625692da17222e3cd6d14a9c8c9939565b505dd610dfac25dcafa721b697a9ed2afa1871ee1ed9b17705fd4b314be885714f317d30ab0828d3f6244a8614f69c527e79b6aae8668c50cd0ea324be9b61822d4c4857d432b2d68a5afa1463a9c61432b69c8a1a966c4df5d50d0dd1c22b4bc9312d22eeb08c4861caf92f53cc89673265dd390b39914e5590469594e459d4b5857d2862d21c45bc2ce97a7e45ca7ac2c68262a1abe52c57dad2fa584acaea28e2ce4c42ac384bf0ab3c46ea8e2d69b93f0dd262c39e706eafe2ce4dd6108ba962fcd0b12bd853d3708d4fd8d051d9b1475fc8590a19b1a4ad17f1620b1705e56243366b4859122e5615a4df574e5)
)
)
)
)
)
(br 206
(br 154
(br 165
(br 174
(k 8 19 0x28c15a4fab614765ce999e3dc2b66946a91a28478af63ac28e3fd5b0ff2be6787f8f74c432e33cbba1e4dc708689c637c33c91878af67b9aabf8788c515a3dc21e3c87b99221e37c7b9e20f7324ad35475aea1fe2c45fcba8c91e23267b9aa2842346495a60857c609de59c9b9472463dc1371c2619d314648c6787b0e31f72ac91b26bb867afe36c2fe67ce99935dccbb060cf5fd5f43c48c7b9831be57ca3af618a30c708bd8a911a48c60cbb9f7274c904ea8e6f9d6928718cf06f8cf5ec7b92332424656c6d342708b89893361c251c6496633e724c1246246698a38ff33cc50598cf97b2ce5fa8e33c1e2b39d314622c48cb8b3e8b8f73545ec17b2fd472cc4b92314733c778f74941c23fcc53acf3)
(br 175
(k 7 16 0xe51c231436d171de1b625c9181acc31b6718c19c3266778cf28e928728c9264394878fb1a63145f4e11de568618db0618cf494569c63c47598205657f38c788db43c8b9aa0e19393fcc31a61c37d5132625646147d8cf2b635e74d39226cf8d995b26261ccf8719e24957b1753acdf19f2de5fc5d436680cc3192cf8729d6051344608f11c2314509fe355770912ea4cc7593161cb3997075b0e59cdf0c09592662ecd8aee6849187f45d43)
(k 9 21 0x604d499f05eda137c6d93a26672828ebf91726e6f8664bda8e352685b71af45cf30cc9fd36e5ed472ee48d25023d773fd391b12ee18a2fa6141be75c8d2fa3edb333ed88518d55dc9d0be9d167c1925f46d30a67db17b419b6cc10a46b3ef08919b35f4999ca0a1684274644e55dd8159d7907997f5f4c28688e5624cd8df89297b6a4d9ab650c33ea197d2b6bba7a34a2b4368d88c38f31b15fda11e51bf352799b356cbbafa05fccf993332df97b30666d4728c9c85fc28cee9d135ecdbc232428cc399f5f567028d674e4a1aeebca8a3ea36e342a29a966c7d5830fa99b51db30d522e3bd772fa09b8bfb62cd9773242b438c72aee1ee4dd9b6447885ec6c59b684bb8db8d0b624cce1afe2fe87afab3aea0bfa8e43ce31b645c7b833ede9a5624cd9bf35e5fc8b8c98df913366cface6f815a6482fce33546297d51c17f336d48ff1bf62db118b326c08648624832145f4c88691b437e3693acf9751914cd671ee798518df266a1ae22f2624be9971453128b9372ee4946bcd08671752724cc698d79bf2b6684f345c9b8f7033e6f8bf70dbf3fc918b88c59b768419e324f32fed7a8e2ea2fa81c40a8a28ac593766d67286b78b78c88c8afe0ff2b5451d64ccf733e306cb83844e4758e1125286c585f30cef246326678718ad142434628629827faee1a51ca1923947b8d527577015633d936f4ccaee6057f0d5304664ad177332b89750384ad11a3c57721a9ca1e0e119f15a7285699e0d13bc678d328c64c7ba6643d772e25d46fcc8ade3042f2cf95b2de6f862dd135a40260d6f3cd1717534a44c7b86bc519fe33c8b9be13acf8eb0708ad9d638c6aaee33d254dd59)
)
)
(br 163
(k 7 15 0x1a12ee37e5dd5b1af07e9be75837d310c13bc678ff0df0fd2fceb16b44d6f0a19d699abe30667cc58898d359cb58718245f50e128cdf39a0bd8bf3ac7b99245c609fa2741fe67cdf1a63bc0a324aba8e1324eb314234e50e133e3dc719aa0e53551357537)
(br 161
(k 7 14 0x1c27f8f71d6918d312332e3acfb05dc6f9976dceb077aee306918fb1bec3abe0704c92c44a93d1c230e6d9de48c70cdb9feb797b0e51d60c71a2695772b25b4778f72ce7da661ee5d4b58644d2aee3dcfb1a645c66c18e7f8c95dc33e64d5918a61c684c89875b4f159d45)
(k 9 19 0x19f244518728df1c23dc2ee6958b3267583acbb9b32fe37cc998a3955d3029298d0695932ce7b8e11c637c60c1e263a1666c38c6f8d999b3dd5d5fcd506a99e66c6f8355d332ed7831cf115a45c898e11de37c1e237cc89aa3bc56b1ab78db97f31a0d531cc6ade7bad60cf9e26a85bccf8eb0e66f8c99a11be1927b8e335437cd29caae835428cdf16e64827cdf1c65095a1ee3ad0d5d41aa3945fa4a2b435486aea0d515aaead659cc08c143c336315230e10c9aced7a1e31613ae78df57c15a638eb16f1d64cd5f1f61ca4342b58d34591062cb79a119eaf98a7885d55f0cd9e2b7b9a15f395a50458a14ccc18e31de3ac6f8294ff0eb57c13a618a31b638cef3c43bcaf9a61670eebd830ce51c2c38c71e691ab69c8354448cf43c788798df1ee5dc878304a331ac39af13930e35a66d931a619343c9caee32acf8cf64467c678f72ee0ff33660d7f2d68787b59f2f643cd35f4614322c998519e5f4a332419c37d6b10f33cc29770df25c2345898216b30a3059b11721e304c2b0e6c433d913543425dd7d322614a515d17b30e30eaea725d4b58ae991354e53c5670bea722d63dc79b923ecc89934cc66c0ce4b8cf10267c6443957d2340d5336798df1cad0aba7896b5bc3dce683fd671ee7882d6789cd3549ca1e1932723cc4e4799933c5670f35bd911c11e6d2ab203cd6f35eb39be1391f411e5891a17537c9c834c67ace7986f97b1e6be98a17e16b2ea6447d11a8b9aa78ab6a2845c6fa6e1ca788708cdace3fc6881be3acc90a134a7090b3f41be214cc99256a6e39406f97b39464a4a4e89511a304799e2ae8bb9833321fa39424abd8eb17b3066fb421be6cd99574c28d69775f55f028cc931a644868c89ca6f83944ea6e2be648d34947d8f31e2ac8728fd0c12ba3245dcbf9912f6928648f1614beabe24a1ca33d5d59c3955943d3d)
)
)
)
(br 162
(br 172
(br 98
(k 9 18 0x1ba1e234c4bcdd2966a86a8d30f2664e08dd1ca468511623ba794e482ce78891255e90c934435485aba14b1f6468898d31de508b11a2e093e3ba3941de688eb1ba528cc99b21639497afa0f34fca59471ba6a8694b58978f327e27c6aad2c5866cc991b56d7d15b2965f48b977615c174c2ee7054b05fd692fc648d31ba1a2789aa2263441b468985704a532ade83823695d12a469ad0aeb821773a64cc8d5a45a45095a5f82ba256012344eb4a100a36a58f324abe8778ff1e61fe33c77a96558b495d32450ca58688dab32574e092f2de2fa20856b16bb87289529c574b71c12fab39f6036b82978d5374e11670528f35dd4b4e461446878b5a13e6a8d69c11ad37a6dcbbade60cbc97530a1fe45ccb9ad5754b15d07d8dd64c5dc5dd4752c3cce09cd5bc1e5382dfafe5acb7b6e2cee19c22ea56ca3ba60899b37057f11a394ae97532adead2d081a2528e6b5a1fe11a35479a7e34a59c9f3c459d3966dd1)
(k 9 23 0x65c4e46bcd2977214648c13445a4be9956146555d09793e4e44bd912541fe2b4b7856b36695c12fa06649562cc28e0afea5864c61a1eb3870593186b7a5e1df2cec985bcad2cc61ad670845c6791a614b797d16b37ca39a632223464ccc99f2d61fe4ccb5b067d94b1171ee5ac9f8b58db18659c52c9f99366c97afeb48689a53825a43ec5ac5b9ee2549f9172944fc8b87749519945daf38246aeea18cb9751e637c46c7b88d0f728eae838c33c63b2608b2b4bb3da2d6aead225ed2833d6725ec8a1e7089b07bad61e4468db27e5b94302d67ba86322858f330ab499228e5dc33c59a1e6985ac979ee43c5bd9106b06885f97f32e59dc15ac97a1e70833c70a1e698bf97750cdd0d112a21e1ac428c2b7a6450b1a67881a51accf43ca38b497f37c7b8f30708e346c799a617f2ee38cf750d4b3549e87086f92f2eab48d50ad08f0df2b4e1272354bf037d6945cb394734c4bcb79670a5384ca85105dc5bd2f3845b8a1986569755a41fe5dcad234fb15d0e15fc4b975296326186a5a5e14b21697b2287821e574d51f49e84c885872568978df2969c99103d8b325e568b119e2d2a18d50ef34c8d13d774f104c8510df27e4bc5694a654295bd06f92f12a6191aa189c94334cdd0e132a26442d2f2725d57d39440a42ce12ea1865f4858e13222c4688d09912fa6490f4f438c6789502cd4b704c890f0e790b3822f97e708c89d13248d0cf0db3247d0382b491a574be9621f4e506f90b1c23688584f8d29c23950f09b17e7b91a6a86a82bab4a1e7286a9925f43254b27525)
)
(br 165
(br 174
(k 7 13 0xa97157b17f1bd2fe60d1291a8d8235471ad1fec181ba38451aee1bac19472351b3141de2fc6ea8e7285dcb398338459cbb9461c636c6fafe3c4d50f11921c233c234df0d31c2a3ace2ce45cbc9832fe458a38cf0a711660d1708b8cf1be24d7b0a3ace2ace11a6518f70f73c4d53cc6bcb38c383bd7b32e61dcf37e735a1018700a1e1927798a27411a7097b1ee6aaee1c5694e68e89a55e443da160d25)
(k 9 20 0x1ca3148b8ef294799251aabb8c29c11c16843dc25e5fddd614cc9aa12f65cc50f4b32344ee86ccc32541ec344bfa5e09228543314704f30ef25e3cc648cf4943a664d2f15a0b123467a4a72834c758f350c70864d2f395ad070a1e45c33cf71926aaee0d537ae7997382664326978c11aa3cd7b33e073c7999f382bd98a3557f27a1aac8b5a25e67c50b6632219764c618cf1ee9793d1ca304798719933557751d6904a91a2fe2eeb499930a6a86a9772864e4e509c9433943cd853c41ca68434a6cc8d56cc2aee928a38e524a3bc628d0b0a694bdb06bc8979b312f0f325e628d15dc32e2fe5dcc546c30a33d7f3cd5b27a0d10e6384798689826280e662a5e7283ccef18a92838462a363cc728df8cba1e37d2556c3748b9a60aafa199314d683157f56c5ecc893925e728d0837c779463c5690bead233ce50c90f131439ea39a650cd5169224ad00c96656916939577306529d119b5f45a4ad4f5751251e925e1de33c64a4a0be79ad26b4494d512f1ee45cbb8f30f74942f67992556cbaafa35a6fc35a5f5c34bc798d551cc1ade1aa394508d09923c42f6f48e511270438c3fc7b8c550c3fcf31ca49422e43c7b92a664729aabbad22f66cc3549289d1098c973cde8cf685770e50684a324a7087fa86bbaf2c883d26fa8e384376379b319219f3cccb9b351c789aa4f451ce56b465c679791d73822f28da8e7b45a4a3902cd8528294e50c52866a95aba82949e9e21b44e85297f2366eb0a3363844e4629ad614384274369be3fc678ad30a799039bb33e2fe385853326a9910a535abaa821c21528d97f11706f8d319e3667f9862de67d4715a7997f0e132e8d98a1be1a68d97f1147dcdd9852ee3fcbf9ca1e63dcd68e50f75dd250b78c565c6987b8ff5ed755f567)
)
(br 174
(br 163
(k 9 17 0x3a264ccb9c13065b4bb87b99f0f744c1ee6a91a655a9183226d085dcd996b1971675ecc3838cf722651b4216d3423143dc9d15634c790c51a658b8211b59ccfa7e6a86cc59d933a6bb867ceb9675dd7b05ecc9c0e6fc67ace44da183439444ccf9aa1ca354bc9a640e66c66db33266845fccfaf66eb8a1c10d0b8651af62241466a9ee11b1e6bdba61aa67cc383146aaf63dc66cc9ba6518d9a7e6483f4a31aa37c448b334dad1e11b32ee64cb7acecaad2059dcf2b6d99835ec60d871b322634d9f04699532417e7a55b09d2cc1b4ad19e1f4d502ccf31fa38c7b9aa4a81c23f5c96542f68d89925444cd53743fc6e8ef19338639ec1af61e63bc7317b0f367cc1995384c528c1b426c598db1c20d31e4ad0b242a3dc9917737a5a43e9626a9ad0df0df079354778eb5ec28c7793e1aa654e131467c6a8f707b932654bb97b724469bae0846c628ef32418e7984d9b638cd506a8c546c34ac19d64f837e2dc7188d5b4d56f53f0c7038c6997e33c4511b254dd22541)
(br 160
(k 8 15 0x6d9a161cc197b1de306cf86dafe3fc5ecc193932a06da2e67d95186382724cf88d384114c93f4654c185986f8ff654698cf3cc66d391a11927e98a0c93cc5b861c648db3cd1717f30a3850f1ee3827259f1a133cd505fd7b37c698679c21b645c7b8e133e7e9396b5670f72361c22dc654c93f46cc798384699e643c7eace62859ce319e3dc8b8798f73245b9aabb86844a9ba3c459cd09830899833dcbb8ff37625042a33c9f1666face3bc878ad3145ec7986795b1bae48f116219e32e59c679c636c78a1e1c63c57703c4bfb0644c719ba1ba679ee6a8d99931c61e2384d5035513366bf9ee3bc7fb8ab583747790a354214db38a18a36c4e8ad6b40df18a7e89d15ad68dd1ac37eb397f0469ba3d25a459da13541e66a98ab690b0951b6d299727c32e4f8f12246541c63cc8dada65cd56f53f)
(k 9 19 0x37e5bce9ad21e6988375b330ee88d98b75e43f437acd879ad2b38f768411266d690f361c1e60b7102324e11c67e8e55a40629e2f3b26396db9c966d671a104a9fab4aded686cd6733e74c1927e8d089533e6e8929cab487bb4b068b38f723633e59c8d8f31ee4987890f1ba3dcc916e6a81ee59da107e8f2e8b0e0e8ace6ec9e8f76859b13d1ba3dda50f727a3966fda53da794ecad23a26bc804929ee3a2b3b321a9214d08df08b8db1de42ad22b6568599a60cfad2429c23044a861cd088a10f1fe3dc6f9131149f05bc4566c7b038c8993ebfba211b1fe6d96f226619ba1922544ea4a1fa144e571423433e3dc5dda12356916918211a744dd24a315a58344fc1a94c43c8bd8e1744314e2b821af1be6fd670e33dda1375870f707ea1e37c61cf70e4a1e0c543c6f94623467b426eb360dd43c7b8f31a664844cf71be4fc6a444c7b87bb3ee89c143da50468db2ce67d1710b11a878b69ee71412a2cebd8f766c65cbd8f7216c3b42788cb821e45c79704bdb3e2fe5bccba2609d162e09973dc2263dcc3a1d62da15a4d55ac2cec99c921e0f774c9e89eade2b6cb87e9973a66dc8593d6858718727a685c30d327e744cdb5e1a1326c399b5dc1a13cd673262f664d1b0bd9a114642d1313f30edd97733eb5ad2ca8788d98f73550687ea7e1e256c509a5136205c51f60e1af63f5d13361fab797703cdd11aabd8a92ee1aa45c6f8a11c685860862a4a7786286a93d3cd9b3c417b1bed685b4409fe6159b18e834caace2ee7b8ef1975acfb061d5b5dcb68718ff1b665464c8d8ceb38cab0a19761d6b43da116706738a5acd6a1e655c90b39975acbb86e9a50cbad63a23a2bf977402d29aa8784fccbad70686fc56d871cab58dfafee29ad1872ce6b4fb66583)
)
)
(br 173
(k 9 19 0x24a3f4628c3ace33dbf147336d790b2ee1e6b78728c53bc3f49c82ec469a55dcb59aa1aa688859fe1a566468861c355a55dcb596761461cd29835b47145299564446c6dd67322be9c2097322322cf8cd9bf2fe42ccf9c22fa609fa0c93227e8d3354db0e11b6324859de12519ebb9873ac17f25c7787095abe88d1933926a9ca878264528df39412a858c51a66a82a4728528e5132569be3cc92afa0678db1f4d55b4684b39dd2f61132ce5ecc89cabe96d2342b53d3c4352c38804bb9dd61d9905dd0f694ca8d28ad33630cbbb0ec28bb9476442ce199794f4afe644df0618619b68b86da1e7e8e49a53268d87243f57b3226c478acebbafa6e81fa778ff4f4cf88797f65c704db9931be5bc9fb363c2385171c110233661cc89752f6db86f92e36e5ec6fccfb826659334aa386fcb79fa3cc928798799337a45bce12f6b38699254f437c79a265d57d0f097d1ca355171a667c34a3c48bad68786f9fe2de6dd3f42d690c3b6e59cbd8bdb82204226c39a5326cc86f8ad3ba1b445c62887917384699aa16b186b38951671b67f97722e6eb0a6445ec7088d9a628e37c29440992384fd1e61875ac1a635e678e159cf30a346c59c6986d3f4c55f446c9c8704853f4629fd01fa4e445374588bd84baee6ab82368815b541)
(br 179
(br 190
(k 9 19 0x5ec27aee8774e5784785c16dc7a4c8bda1134bc6ecdbaee102b4297b0a67cd8b923365fc799331bf60d6f1330dd61c6657b01f6f393a3c26f93d28ebd8374f0af68d81b96b43db718306f9af3ec37cd79ba33d7b7245b4b4822e6f986bd9e228221e37c794cc9baf08a090f5a4614374728c528c61525724788a210f22e7e92f1124943861c21fe38d7b1eee4b765e4bb11719e4b85f9410991fa2dc2a4c5374df04bcbbb766bccf9b75ec22492b6611228c92ada9c83157b0dd5b4f11ac33c58837467a724685ece51e6369a61e60788df30c6e8cf22e44dc30f13cd2f28e25e0e099e36cdd44c698fd1e6cd85f8dd1f670d33019c6e96d724dd8816843c4708dd614d8b06b782a342784d882941e4b49b1614cc9ba2c4784e11a24486e8708df0df8f2342c89badb8b49855bdc113928c7893d1a13c26c42c4374797049c836ebd9be5183e88d15a344f11993ca7098b0a815a16e3eaf61b4c89ca01ca59b425ddc91e2bd8cca72628c88f70b3146e496f3f575)
(k 9 19 0x17902b9a22a47e8810e4af6c29923943542ea529851ca1a63cc7b9aa568b791a1aa0c55dc409a96b56d27a788795dd1aa017ca51863c57b6843c5a918364c6847b9aa17b70595614d89ba0f15e4366bbb323a2c99ad306634ba8c18e08e0b0a5e59336218a3f469aeacd867ccc9751fab585b4d98d31933c23c4e31eeb5b366b5c343c13f1e2469ca5b4cc98d0728c9684d89dd0bdbb2704fc9d13d264c1a66a9e2186eeb0a2346656d5acd68395a113d06c5a1354cd92f37464cc9614c1b2ac382da7e96629464cbb90f0bb9faba9ca13f2ea729a225e5dc528e13546487d9a61aa2a4bb9952ea1a22b56d3c41e6bb9471f6678bd9fb1396cc6990f3267a4a3b3e28e5dccf9bac8875d7b0cdb0e5ed431e62f666d6f226092bd2d096f64c1e96ccbd8ad314c89e233e4fc1a2375c31a6cd8bc93f0f308133e5f99b5ec6eb6e1ad1a60d525ed68fd1a6cd9bf70c898bda66b78166bd9756b45bd9b0bf96f66cca9ba10234cc964d47043c7b8e32ec39b6613f3ec7ba86192204f307b9cb3165d8f325c374798fb2661c63f50f1a602560733e33de93744bce52243963147ea1e3cc7d8cd9a6e092564c4061c6c993d5ec5ed9713f1e638c7b99350c3556d1a678aeeb4811233b2667c5d8f1034c70bba228b115a31417b265c90992d2588e49931e4d50b1295c11020b328c9f8e112a0b4af627cdf0da2545a4e131467b5a1322349c8c541a548bf86dcda9c1366c997b5dd990c56542013da6a8a91b4d6b221c229437c5b8e13546d93903687092a3c4d535a568ca8bd8f73263c49c92a099355e5375850ad32a2950a9391993546b4cc8a51aa224fd5d541)
)
(k 8 15 0x34c644beb82382fe838db37a4408315b330ed686fd6d22612f097baee198633e718719d36cc112d694138279af62f23a63bcdf32e5046ead60e374c3acbdb66bbb6e06d3967a4408d11663cd7f1b3386db92e17f3823457b2f2070dc5664409b11a20f2e0afe332355795ac664664c51babe81aa255e9141322ccb66bbb4a1ba1be729bf35a35474c7f96b1b638225e37c409d63fcbf30c998b6a261c15f4f3037d3d5ac799a62f60eb1e6e1a7e64ade0a15fc32eb583ad7b322d68d28fd7a44086f8d5344c90c8b32342689ba39467cb58cf97b1de219a60e54f4629970db22633ec89ba36644cd699f1ba65d41704394a08684f4b226e8c122593)
)
)
)
)
)
(br 146
(br 163
(k 9 21 0x26e1f5294684cd332394d68ad9b12ee5eccfafa37a39468b1264456cdb97b5d4b7a9657c1c118233d9f2eaaf8694c98d30c99d634cef30673d370708e093719ed2b261d6c18294be8cd384f748cafade1c635a2b633cbfb3e6f83550d0e617717e3259f2fa708cf1a6798af8d30d31c25dcf348c7b8ef0a50c51ca4686ccc318a48c4a8f31b64e827cbb9c2869d6a58778db1561d638c708d54dc3826bd6f0f35dcb397e0c53acd32be99ab20df1aa3fc718f74dc4cd5f060da53ac7ba46b8858848c778f31d637c588d326e7e83bc698eb19e0a98a5080fa75a6e0bf3ac69a463d2142d09d93141a637cfd334c90c119e3dc3ac778669eee68684709d66486f8e31de5fc6850d0e11a633c3846798a304649d60628da765cd192cf86b4e79777857b52c8341d6bb97f3123eaa5ba278430571694624dd99f35a064bea759ad0f0b5abda96c3835e5fcfa89f102274c912a34ceb04dcbfb1216f2f660c6d16f2f6d09e634cbf19e708708b713a728e68d30cf334609c601b84910a5eccd166708eb16e33c609ee9187193f0c348c6784fcff67c48d7b57c8d15f26e1592f2de9710db2f662472c7099931231dd12e228b4a1221892de5f8d330e798869be13e34d1b0e13dc7042746f9771eef0af646831cf3324d51372be37a3144481f42d0c73541823146aa6e48d711892f2f08a2d2870830c1f833df51144f9c22f6d28798ef13e4a9ad33427e48ccd26e7e83f4d299a3e89d0588e11144e86d314a17155d1f51aa1929f8cf1a60699677d49f97546d5b0eb0f71821b617e759921d66285ec679c2182718f72340b11ee5099a3144eb8a0f718e33c698db1e6145a51926aaba5d431634aae93628459811a6ab86694c39bf316798cf1a234c34a799751ee6fcc58c5ab275ade9182f66998a1f44e9235f56d)
(br 165
(k 9 21 0x332b493d2ba0bd9393142f6ae9aa34c4f4e159db3009d5a4c51925d4df1c2b38ef5f4ac87b96f0e14dc9f91b15d3bc6485ec628e10385372b6dd83853723ceb6cc8d8dd89b9c22a4e32861bf0a726e47ad20bd8a55a4812032b2cfa865d4cb83c48f286286ac9c65bcae9de618b78e305187f2de1972de2f98b5a45655d334719de59c2fc4ccbe9b12de564e11e23ac6a9ee7985d4a52ba3344e4758de9f613e2949c8c93ccc50728668a143d59087bea11b234d5574b787dace4f4284599ee7099ebb86a8e12fa564db08d19a3cc558798db3dc18614a70aee3dc6a8db43c6f837cc34dc2ee618d51b63cc36d3f1be0cfaf264d3f2f637d8706aa1e3ccbd9eeae8cb97b21e75cbb93756c4dc6f8f75bd830fb16914a304628f117632439223cbfb2e5dc6ec8708d354709c6053b2ed997f06a86b19a8d9c6678bf9b619e70c6d93359d0f17e1bb2fe4e5970cf9852b26cccb94e618e1062c50db35a42053932243cbd98614a70aee77830a438972b6cf89eb6237e74cc48d521ab4867c619b350ce1ace5ecdf06d9be2ba324999dec3abe072895046895574e327211ead9c25a4324c598abb9670d506dad2565430c29aabd8354c48eb57424475ab25f4e13dc56c5fce314e6ed5f062ca30d52fa7085fd8b33eaface56426cf733c2ee574e31d62f659cf31b72be67846a729fa46197143664679e6394234274c91e633ceb1f619e7b87987313e3663cc688c95ed7d0468cf1be618f314336d890cf9e637c758cb8324688f33ad771ee5e5430c89c11561aade9a5302bb9c2ac87990d0d9af626d7d0cd1d61d662ab2ba8bd8eb1ee0d53cda10c51a2395891c3302be8384eb1ee74c384f35643ad755bcc186cd3712e6245dc708366619c2758c9a1eacab61f636ce1870a8627e6f98357d2f)
(br 161
(k 8 17 0x8698a5dc72ad21cad28332bb9712ce2d6e986fa1ab49922fe4e45dc122bbad25d4f70b49cd77cd798e1911a2384355693dd6748c6989f8558b737c978bb1de31c6183bcb4a66694db0468bb22436d3f394314668668e51f6638609be05dadeb49392ee1cc1826fa366182e23456929460860b5a6d9e23846a861cef1ad14a34591169152344d6aea1753ed0d1c209f21a6f9aa648115dd11a3246a90d18e6983ec638f12ce3243ecdb1aa9f8d348d5f)
(br 159
(k 9 20 0x6843bc6fb1a1be6a9f508d25e355a50dd96f3fc7d8d51b619f2eed997b316718b79774cd6909193a6c585037c6d16217e5499a3044ccc50df43419e728db0bb99a304e30cd18a99ad22558117b3864ccbb8869fd2d6b6af21aa197694c08668fd12a3545f8db5a4e30c71921d15accf16e3166da46b88638db19e18b6ec1e2668fd38c4687f887b5a235835b5390bbb665ec6ed8b4f43f4628678f318a508e5031c8782a254cd0cf314f11712be5dc30ec195f2ee9182dc4db065dc9f18a64860c878ef1d667cc51c614e314598b71de37ccd12312313757c7891b1c637ccd137246624af8fb1beb38afa7a6785a459ccf31448c778df0e33c4cd3cc30657cdf0cf19a9187893e434c9234604b496f17f0c737e4f432479a461dedeb0e21e48cb71876dc9bad66cc57da10324454dcdf9975c4704c089f10f1e2cb9d160c1ca33c6d88ac4833c799892847284a98905a78857d6f0b78fa60d2318327c62992d6b8a0cd1ca36c5ba1e13711e46d5f1832dcde9c63066f818e33c3b8b3b0662a4616d2fe629712d6b489b3ccd55741b61c63547fa1e65c3f47599218a354529e2638b492f3064b9b716b1aa21e1bd3cc5f90f21ac48799335c56959c43c6a8bf17b15d31267d0f60c2ba6d8d51ca38c7993d0cf93d625695ad8707fada4f412e878bf38c3f472a66af87f87f9c63946a8eb4dd5b)
(br 153
(k 7 20 0x2da5d43fc396624529a132ac396736cbaa1e34c57cb39754dc0db56c3dd6743c57cfb15f34c314528c10e518b1c22fcff10b34c1973266bd6b2beb49d10c9ae2609ad3bc7b85197738ccd1ad07f99a3bce11f63dc384d31d616211ab48c53946d0728d3314268a5182be816b2de715693bc7b99a38c7d0c5062ad657cc28a53bc7b8eb2743dcd54dd59)
(br 158
(k 9 19 0x402705b343cc987b91b5ac699675a4384728c996b3069b9971831f6d297d1d338664d691a6b78c183326b59321e1deb7a6ebb8d310f59d3910b3ba5ecca82ee5ece121e304a10eb2eae68ee9c5694605871a63c5392fa07088f4bc789863cc6996b1feb78624bd8fd1a638d0f46c17d65c64d3730e1a6b5a163f42ced9af6366694c0b12b4ab614a56cbb81be395375ec37d8b1c60e0ba6344cd1ca698c597b70c67c9797b6cc75cc58bd9c66dc0ef1c6bdb4ad9aeeb48bb9b719f36e37cb79c35a4e4ab21911c6cf84eafa9c8b38684a561419ab49913941627287d5f57557c0c71c2508790691c24a99a16b2be648fa6246843042de3cccd1d638cc48fa1373241a6b493733442cc12cc1c6669020a8fa8fa9833a216957cc1bca0f77d477b2e6684a0ef1ee3ea57ce116e3cccd1322a4788b10e3304952345a43d8b3102344649891622344293a09f2f64683fc7b9372b6b58dfb0e2ced090f07b2f61be67abe60cbb99a1372be3dc8d1592be669c2228b48153940e15dcaf9921ee608e56b55d)
(k 9 19 0xe313e1f659cb58ef34c57cdf04b8c30b334d6933e31c18670cc70d3376cf9c21692c41a6cf9c27d876caf9775a4cf870b2634cc19de37d6f1ee2ee3261c1186709a548d6f3ac3bccf8eb3061fe5ac2d657c508c534cb7a161d65bd775a5810e50ad99a3542c46a9bd3a6728fb42c5acb70608ca9862c45b99a162728668d3324ef43c18a1f59935a3947b834c87ae21e443cd69bd3bc728df1ee6683ac7f98a3944c8b119286aea1a10e243577177177342b4ad60dd8ef16ed985587121ac988693e1d667cd7adebb869ace1de244cf8df0df6cd5f038ccd192878b4ade3dd6b7d46f4868879c20f21a64687d38c6f8f71926a85c5233760c118a394394d51eeb48b7887b16d28c95ac37c1c3246b4b16b7abee28e08df0e10e13346a9920eb5bcbb9b3735ad5743842fa6450b1c611a3fc869d6c98384eb1c6879831af33e1835b472b221cabeace26e066b167089ba165b4644c748cbe8d797d322c1ade1890708cf1c63c5af0d119e38da55dc5d4565a565d0f1af3065fc234f117e183326708689e234c71a1ec385dcc3a46b78664ac9c2394798f10d3306c3ace37c6cc2f65bcc317b1e2918e35dc37d831e134a3c5894dd5b0fa9a57142a46f8f123448c6990f0e5694508f15e4ba8ad9b31bf122c19231a61cd322668d121a2745f57534a87ab2af8508e0b066843ac879231fe1996bd6706d62459da10ff1bec191a0afb827356f033460b82366e6bea6948d5643169b95f0c5aee5d4b7b9a395ad5753907299316933e64c648cf3ed6f16f2be6f8ff03147098664d6f3ac64cf70ad8b73947ba1e2fa37c7b8eb5d52f)
)
)
)
)
)
)
(br 158
(br 114
(br 120
(k 5 7 0x1624e89912a0a595d204ac98656852ca92722c44e4cd0ad8df1666190b2b57d)
(br 190
(k 7 16 0x61d5f326b497b1a132656c13a708388ad1a66180f44889d1b3294e115f30e86b121f61a6708bf83d14a449e92c56907055f1f6c4af616b15ab4870cb59135a4c29930d351d9f16b296d49595bcba8699592b6859be0d9abe64c5bbae0d156c5b8ad312584a38618ad57d690e099f2b6564bbabe2a56f4bc68467d672de3ac5ec678a5885aee3ace303ed7b33e61b6615a6998357c34cc996f56539)
(k 9 18 0xc8aee15f0af9b324d7b336c89475d4b59673122ee2be9c99934aac8618c89c605133c38cc325c19a37d5f0e30baabe565914e49f97e0bb97b17b57c21c288bf1b69f9e95846649f89ba72acb227d8624e10b0b126f943132189186385611db5d59152c61c1b62dc97ac29f9670c8aeaaf834a28a5eac94b43c272d293f1911b71b7322289e95853704fc9cac2c89f62c23f50f0585914e456a96f094a0b0a7e51d3718143c36ed2abe1b75854b0765b7644deaeae68428296af81c4da8dac495937c1348f2c43e8cd12f2861fe5640a4bf1a6708812b42be50c5ac852c4fd10f2b64dc43d591be1131442fc8510b37d5f10b1867783ecb33267087f8e112e43c7795a1c630c564519f62ac64d0f2dc17e43d5b1865dc42c694c357c37a624448e12fd473f42ce52c588bd8b38a352cc31c242c6f8979762966d8b596f31cfb50ca55a45ac3c2db8c4af60e14dc69ad6b095d06988710a1c44b8e30a26f8344478bf1248788527425e588e13340da274b13f443c698cf0c317e8b8ff0fb1a67095a0b31a237d0b1de50c5b82dc2dd5f2967d86f8e32fc4bd0f1c44dc878d2abe50c4dd473f42dc7e85bca5986384fb12e2fcad295690c59b300aade6cde905f8e270ad2435cd16f2d64e41a22c49d19a1f41be7d8b714316e9790a1126241243481538443c3bca19126247094a56814495085abe44844895384fd5a462422c6685914a708a9132b0b22e28b08c08879b5704709995644bc678b71be16f1c67d87ea1e2ce6986f99e17e33d1715f1c643c5f8cf3fc38cc99472862046996e56830c3bc7d8b32fc6995a1fa0fd59cc99f64e9c22b251c3fc1175ecc8b1222ea1a8e17f6cc98abe564df1432dc0a2105f510a2745dc67cd9abe50ca3991054fd2c5690644b121ab4961735ad)
)
)
(br 74
(k 8 18 0x26e43c5086d8f70f4694cc8fa1c62882d2d29615ecae8f7234d680f45491a7140a9235f55743ec112a0abaca8ca9612be528759776b42ba1e5372be362b4b0a7089788f13934a5a4a50b494aba96732a3c450cac82dc7099732208914666c8d38abd82dd7710b25e3c57b57c0855dca39e6a5ad210aacb4a655e90878c1744b493104e8a33cc5b857c9b9022a4fd1693845a561182e287d4a102248126e5985b91b1e64ba8203a78b2a06950478aeaae842d692b22be56416e51c79ad22d26055923415f3f4978f35a4c1879ab25295d6945a457cc88b4ab2d2b8a18d14651c8587f90b3bc7b8f31b6528d28a160d75664cd0a0a8657cd28509fa28252cca8a53cc2be225a515b21eca9b62d26549b9a601911e4189fa528618d3235693022c2a58b4abad28ad0a08a1574b0b2a708574acb2a58843c668db5a44c87d91a2c4e29825d50d)
(k 9 22 0x64cada825dce08408784e49c327c3ad7b3d2268ad684c08bb9bf3b228aba644b0840b7a0c18d32c2234ef1ee38c5086fa6e0fd14642cdf0fd36c7781d9ee0fd2c4895055d334788d109b88699207e47164c6d302708810d095a224cd06499a6dc4dd8938a505991a2b48d992f31236d3f01c43e8c1102165697056b037ec99be3ace116e3444293f05f8c90df16e50c85182b499a43c8d9395645dc332434f323619a3ad435a4c19410cd5f4c4a9632250c6494129617b2ce8794b1c2688ad5840b093f28e9b866a1e504fd2a4ac8878c91f62b2334beade2c29ca1a17d2ce669a2ca94a0f30bead256cdf2846388f17e1f60bf2fa625691f656cf314730ce3057d692b6508bf36c07f8c59436dcbdbf2c4ac22ee7d5c12fa6885a4519be2866d89d3245bc4e95b2967082fc879a22a450ca111a21a1e64bc5dcd9b323ba86ad243c6899108121aa085bcbb8811a2b493721e605592146dc192a18b71c2868a9584cd1471920bb9b3434cca8eb4886b125ac216cc88919932436c719823855f0af9923eca090f2724fd613f5a50be8bfad23cca504bc898a937d5f3242b657d6916f62456cf3021cf32b54b13a708b796b21e18117e4dca53ea7143b6d9b1214aafad221e3f26856b2be2ee10f26ebb9bf684568bbb02caaba7eb0a1372be5dcc90fa992694b4b0a10f0b152cb394a3c411438c1de3443cd5b2ce57ddd295770718f71e6bb967744734448bba825bd8313915abeb323f2ae99a43575)
)
)
(br 182
(br 106
(br 174
(k 9 20 0x71b2e3dccf1235fc0fae4977374598df17737a1be6e8bb8de9c360dc90718f73363cad20e09ed5ac7968437437ded0511ba684cf33eca84886cde1654c18878589beb5810f1eeb58f2dab42625f50b715a2ee65475ce1b426f5c92096d500aeab3842ab49a1714baabe2d65c4e799b1870f728c699c323639270c648796f437e6a5611bd504c4b3622660da53743dcc10718d323633d415dc079166bd8fd37cdfb421d314e70dbf113316226cd8c599b5ed6f07b85186f1c67997e73c2b4e1acecf830651b3e35a6f4519791e6bd8f3ade2de37afe918d69131ee1ee6787b91326c34cbf91b1eed98519db2ee7043dcd6afe67c0e32fc6ccf76b45bdbb17f67dc50df3b65bccfb2a1d75dda55ed6901c2cdb8ab48e1983226d09231c95d55f51c32e4d838c5fad67b48ba1e33c36d9f03c4cd30687aee2d26f8cface38a25cc39c30e2b0e70c8dbea16733ea09a6234504c911b2f6d299b0cfb8a6956919f14139ebda46a397556c0f7324468dd48c8d8cf9c3332684cb9955a55911b05dd6b38c648f143c6f8d09c9382af8f74c41e67e8c705dcf3216d9ad238c6e82d66d90a8796f07e91b17e6d8df10f38c2b6b49e65bdd316918e36c5a4488c733e79848838d77312b4a160ad42c468469c687b7a0b336c2be65d0f38c6f8b49e64f8878dd0cf30e392b383c8b116e36d411951fa64ca39161665dcbf38c31cbf8db3c42d2b38bf2ee1620566947898a639873cd230208712be2fe468b738c6ec59838899324d288d08d5a4f316919a564df4353f)
(k 8 19 0xb493f2660c918a6f8cd2de3ce274db96f1b4ba86e98772417b2ee6dcb7b5a7d4ba9895a41658734acca8e191784b48dd31219f0ceb4975392d697f57c30e57d3f2d26255b05ec6fad22de6ddc532a695470609c52de6956950dc11770c756cb389fabeb886d4c98cd5a4e48c989f8992be46da5067da532aadaf66357150407b8f33043ccc50e324547192b48d30226b78cd5a54748c0c26f8f719a1132465d46f5bd670898e351d5f17b56c1beb78f7326634684af9235d5591471772de334a19175a4b38d32be56d3321e14758445cbb8f333ead95f31a1950628f2795e9342488c919ab4a8216631459c6697e564234b49921612d209a469c69195f0b12dc314c704685889b11a79a4657c5599e37417e57c668a338d0f17b15b2ce245412b2324df4fd0d)
)
(k 9 19 0xcd262036e648df7840ef1bef09924096f51d696b43221c2a0ab6549710c48b35842eef485ecfd226f08bbb42b48334438b71a61c42fe67ca3324fd48c162784d49125a41020c5a1040ace68569324392392a3b3e2f64d95b0a399233c7f95b37c6b4ad99f58417ea397f2ee8d9ba16622e3bc6a4f099f392a38b33f45087e8f30fd2d23cd9f19eb386d8df204cd504ac8392c1a8217e36c568e348c584c48bb9895a4335412466ea7e0bf4fc7ea62ae8449613229c89f87f8e12be4fcd2a360b3a36324c3b6a6543fca30a31d66253f37cac8558b73040cd3843fd7b46c71451cbf9672d65857b37d411c534a8353902b6a3ad24cdf527206490f1e6978e22e23cc70b7a0e14bc998f315b4e45a4c1a86fa91a0d28a12142d0fa86d37c798c11140eb4e5f52c40e22286d3241b57d7145041c2978f30eb3ce6f8eebda2f6d28cd5a459d3304884511a28e5dcc98f3705695649c8684b88d0a824e48d575b5009248871275691830c4ad25643acb4a7e6f9a11e6ae9396550d11715f12627c9f90f16e304699de42c7d8b58504af9391ec699862dcdf06544e86d284c337451c67cb595f05bc7b37a759230eb3cc77a8e5f825cdf06fb2a51cdd21eb386b4af9be3acb7a5e0c195f7145a5952ce6f8de92316e758ef4fc584af9c550cc91230c0beaaf95d1c12461deaead20c92821deaeb5ada85a491a8e0f35a5b5272be878569654b13f4c50a3ad22ba1696850d1471fa282435c93ead698a77575)
)
(br 126
(br 161
(k 8 17 0x7b8eb06a89f6b4cfb0e326b38359c35c437cc9af6246b7ad24cc59ccf8c99171eebb99130262c60cbb8c3a8e48c44ade1935047da664e43ccb3a7eb084c45188908914652a8e2c26a8c50a50538c5171295475a4c90db0628e51313556951cd317f18e45d231f61f63956f06f8f31b62045fd23064d171bea39a6b4835a5c5475a5411f6b383346fad2b5867c64479d0d6dd692fe0b39a661c6fad25bce516f2468584a8b78d339460912afaea0c31a622e6686d982af85c5170afad2b09aa2e2e28b4ace6d416f5a55f39457c2d2af99a10d2c2b497f35457ce55d58d)
(br 159
(k 9 21 0x34a6dd2f1c61e636ccdace67c6ec979b71be5bd5f5a45bc42c648f367c366b595f33e5bcdb8cfb0e6d8c49dd2de3546fcb79923ccb4aceb086ea7210248c1e63bccd2346e82165087916e43cdb0db16e4dc469de1395041b6858871662fc5b8ef43c9b9230c19be336504b49b61be3ac9f0db48cc921450465cc48b71a4428cd0cb93e3ec6f8eb1832fe919926eb2a1670df27c858c19952c4bb99225460b0a0f316e42c3ec7993e16e9c9be192758759ba62808a588a936c469ca0f32fc6dcbb9c659c6e82c4db1c66250f1773065bd5f06f85f9e64c4bb90aa082c4598599b62dd0f18e3cc6f93e2ce16b2ccbf8b70374bcbce724951a12642349116b2c48504dcbbad623cbf1b65fc5b8c1162c49c62fe5a4468cd1b6858858dd31c30659cc519a3065fcb58ca8a32deb38b097f334bf3cd233555d02dcb39823946a9b333eb0874c918a9132d28c11620e33cc8d0b726e5bc858bf1be2ce1c4c490b1e6bb826e4f9c642c79b3e24660c59893183625b33545a4468891ba72abac6851cae8ce5fc09ab38b12dc5740f2366b4aba4c4d5062851cca8f2244bf355612b615d31a11a25463ac26aa82798cf9890bfa461bd5d2b657d0f14709912221462a826f8fb00bf6548d15d264d50c2ad2529e6374574bb95f3ec879923ad0d)
(br 156
(k 6 11 0x10d5dc65442cc5574b395f13703ea708bf9b6879376543bce51831621e6ca98aae8e0852b4a342585cd1ca1864bcdd6155b)
(br 155
(k 8 20 0x1fd1ca22e0e348cc9875aeed68bbb32b48698e518e31256cdf1ba3a209538c254669693dc6f8eb6540e32465f86e98eca8ca923334451ca70814275b261d6918d319b2c4bb815275b2a3bcc52ea6485fced9b748c57cbf85fcbf1827b9c65bc0d9b263e95628cc71a61c620cdf02dd231ba69a2e6aaba4cc0c59872fe5e4b396f2ea6a9eec998326648c2fceb43424638c728c55a57d12f2461ee6cc918eb51c384508b71520eb64c698ef12a38c1927b8c71c634c204eb48c59cb717b147342c999f5dc64c5f8d99be31c878d99de8b83c2b497f3850b65416e7090f05fd2359ce30dd1666f85fcc9a46326cf8b397f6cc684d29b35acf735437c7782fd7b3ac8586e9aa62aba0cf8dd1ee6aabac69330df0eb24621e5299242c123255951ee37cd55d4199382c98c55a418a6556956cb09755f541)
(br 153
(k 6 14 0x1951ca6eafa1b367c7b8810d2ae22eafe9e951cd697b0376c9ac25f4e4b2a2ee2cc664d518abaace2e259cba8ef31ab5a824c4302b08bfaea0b899a6b46aaeaa0abe2e20e169462afaad985)
(br 163
(br 190
(k 7 15 0x6b4bd8335772ce7946d59f38a604604c999f5c425ebbb3217b302758ef0d69de3acd2aee62836a66c791673966dcd099a19368571295955a45041d73baed9776656906f8cc9de65569315750d29812ee2cecaad25d56f0314eb1be3bc205170d31d637ce15a4e5)
(k 9 21 0x30eb081aa6f8eb1c63b659cc49e635e4bd930bd9e6b78760bf2b659c7b9be5bc6f1bf03c8691025283cc7909a1a4d51ca6f834881334a30e115a394374b719a44ad21821173742fc669c234c8d0b71921b62a4a10b20316bdbb2684eb1a156c709920e484d3dcc91b62dcdd06f8db1466e897112668d35043347a4ecb3e6b43cd675a43841ee4399a2dc698b38e794664a460c73742141d8a31864c836c5b9ba5482d2374bf3845b8c72b410e508ad34c5a4b10dd8a312e48c282709691022348916c1ee6e9b308d1ba5a48921ccd2559502548baf64347091b06d38d5b1ee1a664cc18db061d9328c6bcc59266cc74c5f9c67b91b374584bf8a330645cc10db17b162384f31c63a6146c99ee2f646cdb989167704d29f56cc12e798dd1b638c8dbb60bf3cc5045f97b38c6991b5dc35a59c7b8cd32422e28cdd25458b2ab48b38c18e989b29ccf8c18b3af634c6697e798dd0e08a332634d1717e6d8cf81267988f11628d9f2fe5f828d8b08d146bf851af24d9ee2d25fc0decf97f3dc699c6918faabe6a86085a4f31de698dd1be0d31ba1e666917714450ad99b37c4b8518d33ac918dd6540932d248ceb0eb375950759622b44534a6480a21b4b4ace18e458b49827988b8d312e374df354c508b9aa22e167654228b389a588c504a9626aad21c63ac8d0619a638c758ca9ad1526d9ba2d2779caae864cb10225232d2ca84088a6681bc2fe798f728d232be1c60fa2be5dc1f5ad1b45ec7bae212e4a9620f71f4718bf0e2254c15a4d50979bd22c16f48cb49e6324d322e3340f637a7587628cef04b8eb5a4df059d5d0df5a4c39413ccd53145842be505b32620f7354718eb5dc1d63dcbdb4a33e654d99be6d4de85fd7b6845accf923282c9ae2b496f0caac25bca929408b84337c48d932c414a58912b495d39575)
)
(k 8 19 0xc588d2ee1b61b660ce317719f36a30e6e9a55fccb9ee6a8df1de3155d2ea0d099325462b62784c48798f73261b6878e48b10cef683dc4a9b638c5a4df204382d99c967c0d999548ce319536d0f1be1b36559f19f3166cc6f8b35acd505accf93e32a869be43cc557422e342448812461e665d9f6557b1955f408a2463dccf9aa1be62aba294b4aeab392f19f316131112668878e31be6a967085b5a354c55746ccbb8c91b33146a99f322baabe21e3268b8b8a5e176c486e86a58736c2466d8708b125436c599aa1a5354ca9c63150f05ed9535269462a2e67cbf9be0c512abd8893bd5d08bb068d826cc50ddb4a2ce18a86b2ab49875f55b)
)
)
)
)
)
)
(br 186
(k 9 16 0xac94b2d66940c714674ccfa1643cf11ca37c7b89b9672be1be3dc57cd48c52e27889b97f2bed2af60c53c46d8e31ee87a961a9136af8d34c437ca595f02fd7b18e52cf31ee6482e2bd8c50c552c24628abe2fe648fad2a8e2e234ae49a10df1e2694d3025d3719e718df19a5b8e48e357c12359c2f6519db51c4f9e619e6f8b721e62a826a83143c81573472876c4486f872428718b71363f250dd93042041026da9651cd1048cad2043ea7646795a228d139451cac851d7973437c67d5f2eeec98ab48c90a394b1226f9431e61db1bea386f8718df1c55f09b8df51c8796e06f9229b9a61a6394718f7246a1ad229645c14b17ea392f5a4f33140f3315bd30a07b8e2214c104d8d3286798e31e433eaf97726e48ad2d284b8369431464c87441e89188262861132798db1623dcc914b2de56c9b8e697751c30efaabec89aa2d2644ac83acc50a1ad22852332218a1426f8db1ee334c951c3266f8f71d61d6395592ba9b83c9f532250d396540b72723895a1a62c46d04e4b139469852cfb0d330c51ccf1472dcdf1e6051c6d0f2b48bf96952cdf324c55f50d)
(br 190
(k 8 18 0x272349be2c2708f304bc7f9473126f825ea59d91921294a33e52cc10619473147085b85dd47314c119a79ad219f5a4b8872cb495b326df8c09a928ecd8bd95b13e97a96b083840d19a0f325e226a3867ab6296b08e262a822be314bb9414e5a5037c798eb1a62f65dd472342f6a58c12941c25299ab48bfa720f325e628e150429659ca39c92b49cab2da831424ad21b34bca3ab25845653965425e3cc6098a12f1e6a0ab625eaf89795f282b09391e53ea6eb0a332584fa9412720f08f20a39e64bcc5334a0ad212f1e63030298a725590dd2b29cb6a097a96fa9332b23327255f2f6c28da1134bcc497713733e2de43ca3a5e605590e1ab26a4cf828cc321e3fc43c7f846a2eb48db4bc69a960d297b0dc1692f68b8ff30ca38d615b57c62a5e1862ac6d96734d4b16eb09330bbabe34c45c33ec2ace2eeaf9b55ec34ca31d609b9d63eacfabe65d594e4e5)
(br 114
(k 9 21 0x4bc3665bcc99134bc91a8e06fb123745bad21916fcbc8c54fd6113f2ee30eb387db061673fcc19775bc59cd3037c5b9bab4a8ea184dc9fb22604879c90b7b2260569564564565374e464c64c87b162015a471afe21e26e2b2784e69a50a236638c91ad2bfa16071b1661d2357d3f17f17f342605691ba0bfab2225bd21a1375ac59ad29f817f5acbc96770cc1a7e5199f2f66f81be4dd0b1123bd6b56c98844d7f0d29695fc4b8e196b26e45cbf0bfad24fd5f1691de69851917374df51c1c6bf81e248d7f42c5f8b399e0a2234e321a9f83756919f57c28cc18914fcdf6240db70c698d516ea3827e4699561cdd0b743c7d8b38df1aa1a5366618b7b5a2dc6aa8e9bac215f38c6d835ac98e31dea383bc71b8644d5f19f2b2715831aa1fe35445c4085f9ad51cd29c51aabd8c18cf16670b126f8c098731667c3fc59cc39c2c48c3af61a6384bd9aa0c3851a8e469bec1ac2a580d337475c2296f3129f98e28c75b5a6941f63fd232260cf4fca30bf8ff37433d3f2b67591a3125dd7b056d9f137382bd9e2565954e55d16f16f1be4bc3fd3f294286529870df2460b392f624a519a1b669a8602a254d51774cd5f5a457d792624dc0e14bc6f469a86568d5099161294dd5645fc3ec7797f2164353f16f2fe4345a4ac831d6f5ad3f35421a6ab121aa6cc449892ceb09315758d04bccf132528392b665457c698c556457cb08a51aa09b94a2246ab82ac84bd5f18a294584d552d6903c4b4a7e67cbd9be4c45a4684b096952c98836c6f93a1c64aa7e2d24290d3547053957585)
(br 134
(br 198
(k 7 15 0x13f27212f19a6ea86384c8845c668df25e645432664dc4ccb797b12f1fe1fe2fd894fcb8ac2143585390b0ad2335410c11baaeb4a0e31feb089f939564a08e16140f08f2245690e34cd5f1611e643caf8df4fc5ec9f8f74dc45c2be67cd9ad2b0a8626e57c698e1071a463dd43564d5)
(br 174
(k 9 20 0x54b2a7983c2285950c71a63fc36a8252cf33849c8a393f13f4e4dd052d611231f67991a608a593f1e64e4a085653727e1fe1e54115a13f5a46e941392c48b49e1051cb38e2ec9a1504ac8624e18eb37d3f3cc51cb786e9e5624d993f5844fc27e5b875b42a0a72ca8c19891e6584609396940f328ede9611c49c89504119e374c10a0851cb3a82799611c416e1d6d0a829cb2b0685046e8c9274342564a10f2324450128792b44a81b471114f31821be28e505955842c43ac6e8df2b222a72e298a14b13a6e8b0858a72a08f293f2b20df1c238274471504f30e15849cb2ac28764989e64e46e8c11bd14279433ef48dfc1a3c84117113f1711c2a09e64e5b53142fea08c518216127264c9b1a6384dd614850db3660a33ea79862470bea37e67ca337d672fe1673cd770d32fe306714bf8b73846da1e3dc44c1af2fec39ba7b8f309125c314708cf97b504bf17f1e6648bf8c53125ec70826d7b18a384bf02dcf75fcb09953742ce334f31b63dcc95a412239e59c67af62ce5bc3c89116203a59cc531cf31ba36c234bf9c691a8e28e5a45ed7f3eaaf89195f56457d3105a46e9c226c629131b60bf314709bea38bfaee036b3e1c234c53ad2352234cf8d328cf31ba0b612434c5dbea35267ca337c6da2e57c878f752c0504f0882b398a798e32be37487a7e15f31264cdf18e2fe7b8d34dcd5)
(br 202
(k 9 22 0xb880e11ba7f8eb51c6493a0eb1be2fd473cc2b43ca821bd3fc798eb50d6910f2829c81bab3a864e4ad93f0d084896e6f8d10fb24651ca09c21f63cc2c9924eac219f2de9f81be97ade9b89bb021672de9b8fb1e651c64ca3a86b4812f65d6f73539564184448810f21a42b22c44d03a388ac9324e4a501fea3a5e4e82ceb78df51cf312f50c6f4a184b8eb0979471e4688c90d24ead21c2375332b613a9fac21920e111ad88f2725410798df1e4509414e433e5bd3f0df27e9b98118128e1fe3ed2f09d32679ad21429cab2192204448790d231430243c9fab22c4e48e22b24c9392941509d04596128630e336ac9f60f351cbf0c9028cac9fe33d2f5a5370c914a6c4e4a826f8d3314294d10942d24fc9c8b737c51cb09590b2708b11dd1523846281a4790c23441fe919c6384ad0a12829c94a668708c91ba14138417e4dce12043495a6244c87127223414737c384ad0e10f266ad20df59c8b87d8dd4bc8793328228662497a7e0e10f2b48dd3356104bc490e2b49c95645653931428227eac9393158511421e12f0f4710fb2b4e11710c507ab09591466e8b10b78d33cc50ca30618f338c2fca18d326e2c2a09c2568718dd18a2482a4e31b65bcaca726692a15b27ea0817b32e61cf337c5ec79ade625471ed3c2a086ea86b4843d930c39be1bea195b1e15056906fa86b7850cf31c66253f5841ee9b850cf34fc879695642943825c4b095a3c82deac8f24fc950384795a4b8a822d229426859324564b1334d5)
(k 8 18 0x3745085ecdea82428274b89ba32457d410b885a4489be3ac70ab24e49d3927b45884c8a58151ba709411622d26090a0d224437485392d2bba2289f97709733e25e30c51a964ccdd13f2ee648978b092f52cc4ad22c212f37c7598a2c57114b2e2988a5a6e1893746284bc358cdad2708ad16e16e33e6f8ad31479162a0837d5b2fe1be0bf4bc4bcf32c270844dbd13a62a9619f1bd314cf1929fab20c51526e8a10eb504588c14e4a505c4569926f8599e63ac2c22454b2b270857c5b9322d2374c51422b4408a09620afad23754b1b1504e10bf0d0ac22654b1623cc9c8a1304856b457c33661cb095f1e5691170699e657c988d2ac23b83157112f57d691772e2bf860cd0a825c4a352c2b6226af9ad312b4a6e0b757c19f59d41312312b489b3cc87a7e1c933e2becc96952c39a5a4f321e37d3f564d5)
)
)
)
(br 106
(br 159
(k 7 13 0x33e60c398f4afe638bb42c5f819aca891246859b616636d1b11b0b596743c9f3122ce4dd2316728224423459c6dad291848d69312c68a32dc5a44693717730626e24c56ad65852302350f2be428e619f35ab48bf15ac4a16718326a39770f10bf8fa4598e2fc185192505b370c3667ad2332e3259f2d2b398a0e6859e609f3cc7195f21621618a42cf303c98a59ad20c521627cf328c27c7990b634df)
(br 165
(k 8 16 0xbd9695046d8c904599e0cd3cc8d88d8b333cd31362d2694cf8d285b1221b4f33842ce5656914667cdf0cf85999e76c5f97f3cd7b51c37c1be564bbad28dabe070ace3346ead267c16748c59ce167c2fcbb98b1a6234cfad230a16748c60b3e2d2d7af6798cf0c922667ca3833c1b8491bd7b0da28e324a30568b12fc469c26f8698a333e6da2e028d471928b95937cbf8e34dc62c2c25fcc9936bd8918dd03b2b25fcbbad2709ee15a1a4418a71a21c52b28d97f38c5ecf11ee36d0f)
(k 9 21 0xe33cc67833ce19a665c708bd9136156b1922dc6d8b3859c9f166698b582ee67ad65fd9f056ad60cbb0a48d6b6ec6d4d990e246c389d59c62d833846d8f143c16961c9b18a3842dc1ba5b8c933e6f8db1e20bf35ebd99f3cd67030a56d7b59cf35dc8da2e05f98548c17e23d230953756b3846bc59c1e8851926e8972dc6786bd7b18913e33d9f19f6cc9b3dc6146e97730623644cb48dd22ebd859ccf1ba70abe11638c4a8b31950f367c6d8f726c7091318a1ee22e2ce3dc4dad2bd86397b1af0d69eebf9675a4b718a0b097f366359673dce137411a334b387998a2dc59cdd5a46d8b48b596e7b99222619f19a375672d619a3663cd671c70186691726c33d135a4d308999e22e33ca32013763845dd675a4314de8e130ef38166708d33ccc704f9be3cc89b3e1cf37ce29a52fe15b19e79b3ebd8374e116e5ecf75045dcc396f18e3b67b8910df89b3dca31cf2f66946d8c38f70bf2cebd8d31bc1a633ebd983312b396f316e08698dfb4a18b3dcc3b123162fcb3af633c2eeb38f730e60dcf28cf31690e14467b8588c59b33dc5faf6042b3e708b70f75eca30cf9cf162bd8a31bd7f48c38a62c5a5c133e718db1a111b1c6b49be33e59cc5beaafa8e0f36bc2d671a1e2dc6f8cb8c72d25ed5f1ee9881266845b99e87913067af661c17b254b71c234d230d316b3850f38c62430eb586e96e8999f37c33e09f0ec368b30de28cdf45c2cebd9c644d47041893246a386a4ca9b35eccf848c498a35ed4726c19ebdb2e17f2d6918cf3266cccb8558e317f48c67a8e709ee2f62ce8799f22e42c788df56d371791921eebf83cc17e66c6fb82709975fd691692feaf865cd297f3848992309198e67c878d30d0ad2694e142c5a4384cb90b43cbf9c60b764cde99b2be6f831d9b28e48cf74dd59)
)
)
(k 8 18 0xb49d716127e57c548618a393f5ac8d30416952c8d2624fd1b0ac97b234b0a723265fc8d88505acc3234c11141c30b492a6b5891ad470b4a8e5adb31893669b93f1f619b112bf9892d209933c2d6bd9925195927e3acdf0de9e71835ec26c9516735a44d6951c9890f0951672dcc4a7e8db2a0649be46d4b37e19b57cc4a7e504305390b58a930452c9fa362f6312b7a724a81fe8d9371bea085051b1236253f655850bd93f59cc19471a5167226b488b8ff0e6a08f10c496936a469ad10f1cd4b0654c90d2de8cf4fd1b0870d22a41e4518a914b11b51d7b11328e4f99e14b1febda2e0d25ac0cab8228d7b23445ca113ea38518ff1e25654b08d504b098622e13f22c792dc2f61cc4f90622e27ca094b1bd564b09861f60c19f64693e519926f831c2349f16e7f98219a3842549f9b52825648d4e4c5)
)
)
)
)
)
)
)
)
)
)
)
(br 154
(br 165
(k 8 17 0xb50c15fc6b479a4a1a170cc887f16a4cd750ff1ee3425d53902d4c893d6b4e14957705a8a136a9eb120929e65fcd0872b1224abba7ade8928e343416f5d4f31bd1d337a6fcf34e44f4d89bd2625d4df5f45dcc986b59b306bca9e1431be19332567434beae20db48c6f8718e50ff384394cf0df324ad037da54e43846fa4a869852e2192192868df5d44c57d57c1932fe4ddc52722de21e3fc678c997f384628c11925d57726e56b5a26e6b48b97718a2345a837d7f2865d4c943559033c70afe37a7883ac679be34d8906f4df1d6e190f5d451c6186f93729e758ab1625dc3ec878eb33c284e14942f619e759be494c131464cb394726e2fa324bfb3e1e60c95fdc52fa177246305e1494c4af60a13850f2b449449418a33d2513251858aea152879e213764cf68679be5d57d3955d)
(k 9 18 0x625133061b69181ca91ad6bca9e19e2d4f116732ebe8c4891848d9b6254f1235fd6d2ea35e9e82622b52353d43067a4a2fab58758dbb1a434b68e292517948dad0758d32c4c1aeea191357c1be73d3727a27ab5837d371e63c57f2eaac8b598b05c8cf125314a107faf667c899935f41827e89d18a64a6e0679be3bc49437d753ac3ac3d8cf3cc16267982628e199f2f6729e218e5ec7e9af1d6af8af9772f67841825686b4b3b0e3047d4953f43c433d2319f4dd2564c60c7d8c51fa494314729e2e28919370609fa15a1b58d33e37a304f1704314728fd6a4b6b121774dc35a98b0e57c899235fd4f0fb1b318227431c6997b314a10919e65acba9921ca78ab20608928ad19e70a6e508b38778eb4dc4e9920bb962729e29eaba0c19772f638a3ac6d90b4941ca3c5231d6c487e8f15fd4f5746087e8bb9ca5653d43c1c29297f3263cc5c47596d1972ce45c1febc97522ebbabea196b092bda5d4b58ba9f66f487ab20beb5e08d172a19d6afa8e9983fc778eb1be305ad0db2ce6458d1915d43fc758c5336b68759931561b6193182bead6878678971d67d9870eb0eb3848b8e999eaf96f0971d6304c39912beb6a9e1c26143ec91833cb5384ad21e304de8384ad34a6d4c8b1a31457d0d56539)
)
(br 158
(br 165
(k 8 16 0x59cb79693623624957b1252c2778326df9ad5a4e889b8d69ca494c394758416151c9f9874955d0e8ababab062ba7d4b48b4b5a61c08d574d6a4a5a4d28929ca1d66c57551da10adb4a236a395d0a55d4c2b361de50c8d98508798633c2b659ce115264ca1926342384a50eb2b65bcb397f51d2510f1e63bc7f97f06eb0a6f5672de9c8ae90f16a5bcb3aeabb8584a91430dd304b516135a2d43ba6eb32d283fcc31b634c0d68e27950c9c22e5691ba147366375175ecdf17737a36ab3a727286b4b50b52d2729a11b617e2a4a51729282d4e50d359caeaeac48312cb9673cc8d9392c23126c4b0939694664384d6967332f68b902c9c230451ccf0f334cb534a275250e11de0ef146bb8cf9692f66fb1224af68cb92526e61cbbb2613724a51d9f2ce61cadac22ee5847596f4e4e510f38659c779615d57d)
(br 174
(k 8 16 0x87843cb49932ea649fa4340b13f4669a136ab49ca26e085a6ee89895d43c5250b59774dd850e5172304189495c17945ad855a439a6d4fd07e9611124c9ba3c4382684c486f9429b85ca1e1e45dc6996b1de78a4a0fd13e59dd12da09b98770c8799a395bd312ba8bb8c38c124a5a56b034dc15ad932eac2bea3a89b9691720db43cc38d0a6e51cfd030e5face2acbf8dd5a44fcfb1594dcdf1e218243c1e6569773c43ca4ad686e82ee56c65cb39bf68446c87b0a64851c2fd6b1935dcc916b28e6d9ba4282e4cbbea2d664c3344c93e0d242985374953f43a272416e7ad370fd66c7d9873c2429ba2e5890c909b992668bba1aba8799e2ca8779371ba3ec868f08709ba0f337e42da12621870fe56cc9374853f43a2214dd172c486185ddcd3125ac2d6618cf3c53716727e2cebb8d0ad61372d6734cd564c4ad213e1e27f8d361c0bb99ae696b4dce14948d)
(br 163
(k 7 13 0xe1374929ad17d2b266cf106bca91893946b4c1a6eb097d1e22fab39315bc5847f8ac9772de5acb69673c53f0db1de30470864ceb0c91ba7e9890c91ba2da3cce11b4b51b3156192b09890b31e297b4a3365fcc88645432d6db85fcb79836bce99916b430c698dd6d45292a25e274061a86518b72d458b6217f3224bdad3ba294850bf1c2294ad0709d61a66d86e8b937c718699de7e86d46d4896dcb39ad0d32e56139569)
(br 161
(k 7 15 0x5841d6d690d2d44fcbb86cc64864b2a5d50d0708e32d5ad05b8e31fe31d7727e36ce5584fb0648e11b69f96d1ee1ca22d6f1613d22d4f28a51cab49ba0b0aeeb49972de37cd30bb9b33366e825edb9f65d50d02b92f6dce505bc669522d49c895654b4bd2c38b58c322e32a979750c91ca18239559342494c4ad2b38f1)
(br 172
(k 8 20 0xe14bd690f35bc8d8c99831ee5acb38c98858e12b46198d0d296b21a74cfb97f4fc699cf326bb870ace2d6654899835bd37066aee59d0f1a52ee64d7d4e406959f36a1b4e11ba5a8978d2995374956b466836ead98b2d65ec8b87daeed284e4b514a6d47d9911125f4e13945f487a1ab08328b51ba2d63345a86e9175ec7792a16b38c4d8b71bac29821f52942f6528b51b46946d92a382654654d2b326689b97d21e18e34cb78ddafa6b4b104c96ad29ca16b2ee9b86b4dfb865dc5dd831e6b789b9672ee56cc9afa34c34d1b38525)
(k 9 20 0x859cab582ee6349938c3a8bd8ee8fb5dc5ec1c6529cab5b4a31217738c5a4c3b12728645776b5b50951ca6b4395892d292816c4aad6312b390d655b317b187624cd85ec878b75dc85872b363246db5a4359303fd0d36a1d4ca92512abb8bdace7983126f90f1a146cdd1721ba668f113912f43cb088509b9fa648ad1393840fd43c42961334708c96943f4648e12de8697d13910f26e7e8b087e8cab128d9392a4dd16131238d692946bc4e59512f1e67f8c91895f433c718f31928686d2d42d2708799823a2668e896b0fd684fe89b90d21e375e929419a375370cd43c78b2a72461c9b969774665ed1a522e4bc384ff1a55acb51b72ce1e645c6e8db25e59de97d45dc5dd9919517725e7ebd22d262469a1a36e664b53eae692a1c22ee599670cd3127f96b0f136c528d2afa33e2d20b5989294bbb66de97d0cb94ae8b823686790b1be36c2fa5a9e214a66b323d226e34c87b2a4aa4a0db9a57d5872ce0dd4e4b08b39cf32e32ef4818659ad6d2beac1845cb39971af695f56cc58418726e45dc17d425e3f5c16949fad6cd8b482fd6921e374a56843f434239e59df54dd395dc1b6878dd10f2958906cd9132e5ddf5169386d087d5696260d1e924a58443cb798722ec49a116f5ddcd1a516934ab58d2aee735dd05ecc3a1e1869b967494b78c396f24a59d6b0e0a16979615f4e50cd1e23f4304528bb90b1e666c9799a1b64dcfd0f10fd43cb52721dd5f59166436e1b625cfd25e59d0f1a14e4e50ff3421fe3250f2fa86aea3360619fe3bd8722e3825bd370c3386b3ad60c8b825d48db6661cb3887ba63cd776155b)
)
)
)
)
)
(br 126
(br 161
(k 7 14 0xb0814aafad24e4b0b4a246da9c516733e5bc3dd77246ca82e2714254869716955f32ab494749472caf864c698c33ac6e8af92f384591a5434b883ecdf0b49a6324ef0c325e3cceb117374c50a39b3374e29a52460b5382a3ad2da8a789192f57cb4a4ab683dd7703ad6d26238c6f9f616d324b91a9216494e557c35a72cb3977584af8e548d75)
(k 9 22 0xbe85ad69182c295d0142be9626998a1a5294c295d0b59895a4e536c14a31461cdf5a4b7a160e148c17f61c1b65b8bf1867286998a6e9251671427041e731c7511a5f5250eb31664c3ad7f39439579192918c59a917b5fcb592557d5d2621a557c0750db1d6d694291a4a0f71e62c96a35a5ecc4afab68cd8b519259c7297d0df075075324be8e548d5d0918ef2e4bfabeba8759a53925bc34c529ba0eb5b4ae9750e34955f46c59cb89e5060b2666cd29612ced68b39ca17911e1c17944d2c46e8b90eb1de79cc50326d9ace60cbd9c52365adb52b665d951eeae8bf9613121be36a778c91b4aeadab4a8e0cb9c53cc6d8326da9a537c758b50b13266b5852da648c29250e63346f97e03dd855ac7599210b17e324df1c279b86b49830628bf3ac6d86d2e2254ca8e551c8795f4bc5f4c297f02dc85a1e34d251776943367b95f63457c858f31b6c2ac25e43ec878db21657c6e8b8b0ab68bb85acc99615f4dd16d2c25d492abea3836d5f0d36fc7997756d3303765845faee5ac7b88ba5ebe92512f35ac2ad219266c85a660e525e6b56924aa3856d472465ac2be5dc7d8cd48c4f9171c10f71d6928758df2ce72a8e708a39672dc17f2c22ce62b2aa38bbb0a64872a16ae86f8b1055b5a1be3ac91aba64aea9b845c858f32ee2ee7a4cc8dd0feb58bb92559d7d30a30ab685dc9b9872ce37d251dd39ac28384614db43c624b3a46b6ab60868951ca6d8e137460ceb17d34abb82556b6141b660d2530a5b55b5845b48b8eb17d2661fdaf24a5dc5e465cb38b95b55b57d39)
)
(br 134
(br 161
(k 8 17 0x5c4d68a502b46098936a3946e94a6b470ad20c494a335a51ca385611a54e436a528709ca5a55963437433457cdd2d464864ac2192c88314c4b06684b892f6d42d41465a4df4bda51872d21c227e37dad0db4bd5f4956d0c52fe3ec608e50d69312b2e69626443145a9920628cd1a6a595f2d45086f95f2466484bce88eb24aafb223aaea25e494bd9c52ea4e42ce61c791ca2ce30cc3991384384db1592ee648648c19892665bc9f96e27e519ba22e69861cb7a7e45d2358595)
(br 165
(k 8 15 0x38262a5eac8bd95f4e4b08714de9773269c8e294f2be61cb3ac272825eafad218a57c714f30c909bb8a708db1ca97ab219b61cb38f75842f61d6374c5565396142ee1825657d3ccb885657d1ca5c46da5e1bf1feac9793069cb6a0c15a46c4e28db1cabe8af88d4e42d256c2d47fb0ebe8f7585a507595257c668c19c634c6f85a4b08b4ace5646698a34c7b9e62f63ac79a4612f1beaf9b62ce30c9798312f2ee1d69bab270a4a19757c2be4dccbb8a628c39672fe5dc5dd853cc728b393f21e3dc234798e11931e6beaee1a61be43cf0abee8a4a0928f76fcd9afab0aba0eb1fe728df17730e1ca758db22e4bc648be9beaf8d306d95d0c5565cd3221be36cc908a26e43c43d7725ebeb2e18a394668798db0fa2d4c969575)
(k 9 20 0x16e6f9832de2de3fcaf85f4e2aba5bcd6a4aac856c758a337d75059c7095f37c728c298d34a19266c29470865d854062e4c917e799be30a64c929b6394075614df1ca89a9eb48cd86fa263dd6f4bc7ec62433634cf31ba3acc516abe8e512f3266c5850e29853cd5d2de988d29771c21c23acbb9691ee928bb8324f71ad1b63dd8919334a495775a4324698c53ecf34cc06bcd4b12e2b365ec9298318325eb397734abe9850db0f325e2d4814dea0d0d2c99255f43742c4da98731492b12b686557d336644e093702c5973ec45ccd9a672859cbbb0a14a3957d11a6e866cbb92f366be86f8cd9b33ad373155919b2f619366cc18db1e64bd7d2ee1c530abdab2b086e8951ca3ac38ccf22e4943666bcbbafa60c664bf9a15d4c6ab2af82a42c4c138c2be759a61d6728df01a647aee624af9d643d3718537479ab69c83126e9fe3940f228ccf18e718eb0c48e5584ae95f1772be6782ee57d612ba5f8c70b133cfb0a31892fcc18b096d2d257ccd38c1372fce118e33ceb4943122c4e3167374c10564ad9ba7f8eb02acff2a45b9c63ec18e0dd2dce33fd5f4e428cd68c98e32d2ac85b4ae9593fd83066956312718e157cdf0bb1ca37c5f8aca1e1f666c6f98764cc1a5e1fe2d428cc1a5e30425ec998337cc91892c24bcbb8a529e5642ce6c4bd98a11a574e31721772ceb095d2b2709f60fb30e628b097b294614cf95d3845c99217b12e625610c299531270aba342b68f69c5565233cd3f)
)
)
(br 110
(k 7 13 0xea32451c9fad613a6186b5c12da1d5890349422543a81ec752151b71451cda8234a327e6f8be98738a60cb75840ea15654895161234ff3045ac28ebfb8a1d6315891694fc37c2dd3f584336c49b52c23ecb482b6b0ad25f54746c38d3165452c67865d4b29eaf869a3664cbb9610f721e0e12becd9774fd6b09f8c55648d961655850bd93201a46b19abd99e2ac624b718915a11a44ad20c53fc618b728cdf3955d)
(br 146
(br 174
(k 9 18 0xd98fb1fe0e0b2e59cbcb26385771bb1beaf8708b498564c7bad61be34c27c878ef1c2cb987043d930a938caf8f733c07b10f33c758ac9dedd91b6ccc35dc30c6f470aee3dd830df0cf5dcac97f0973bcf317f23643c43d6715f61c7b9b60d99ca568db19a1566cc66aee17f3843857b2d23acf730e91a961b32f667c87ace1c631475aee61c9bab619e33e43ce1abe60c6fd670cf3dc0ef67d83246c3843cbd9853845a4cf5dc384bd8e31931c6bba6ea787d54b0f32fa918ff0f30678b334c6289d33ebe8608ef2b667d4b26e1ee91946078a465f59f30e3fc77833cc5a465f49b9ee3165fcada363f85197d1a11c24dcf72bef381c29195f28426ec986cdad0f367d871ee7886096126e1e733ea796164c79cb3ab6be98e0d319e53c41a7154b2fa61ce131465c18a46b262dcbf9ca7581d648dad1ad78537091afe35a5fce287046988d74ccf9e27986688d3854b1232b667c304cb95b64cbb8ad9c9326684cfb125ad7d123312afaf6a382c5c50cd1de4dcaf8cf67c2be6245b9c2878eb0569426242b44a989172394624156b421e37cc51ca304750e31be1cc28e7098d1be3ac9f0708cf3e6a587097ec491ae6816257c57ca3b5a6682298a50817752caf99e3ec5f828ccf1fe2fce31de8783ccc53ac8d7846b438c9f31253c18a678db43c18a678db19a638eb3c42ee625cd36a32e684c4c1a0e539a685892c2fa848cc69a1625c55a53f)
(br 182
(k 8 15 0x3127146da1e16ac18df61cd2842c7f9891b4719a532e37d5f0624ff1d636c78b0e312b48334778dd9233ece11e237662ccf0ad08d3345b9c637c2b64bccd36d5f0afa5e7a4d69895853f070afa3c443d8306b4cd36c67abe31257c7bad618760cdf96b48c664de9850ef4cd0b25ea7891859c6d87d8e31be36d8925e9f83ed3f1fe91abe0e2abe66ad23dd430629d656c2de714dfafa644d69e217133c9985f8b54fc0d30e1624b88f167d1b56d5f061989384698eb15f2ce9f97548d47)
(br 198
(k 7 12 0xc196b25e6245acb399531232a638bd96b3129bac22ce2d66453f2be4bc9b8b59b71822be624be92f3943949516b6156953c10b2be4bd8b2d6a7ae220934a718af99558460cc89372163fa0b2d6afaa7a721916b4e8825ef4897ae26255f1ca36660cd09891eee29955a543)
(br 214
(k 9 23 0x1f51ca0a199a1ca5abea0a23959134aaf8618e319e25e34c7b44512a2345a8cf38434c70845314234628296c887a7084c8d337a0b46287d1c25a9ca33e5ec7784dc7355f4e4a583945a8ad10a2553929e52d2305a87f23452d2f15a26e164952cc08d48c9515a6f46138443c08d1429c89529670a461233847787d29ebb8998ef1be4b8f20a121e4dc699660f7284bd9a548c3cc6295f21e678d207a0944f8d316a2665bc2ee2cc8587b0b4e11330b770c5f91ac889c86d7f4890a590f24642c678db1b438c9530437a709931e61c2918778f30fabb8e51825899aac82ee1de9b8d0abe629a5564b3aea071264628e110b1fe3846091a034c8d394c286d224308696443c84fc43c69abe09f0d2a3a961be2e5370e348c8d1231e51a426e51d3f03cd471eec5a465dc729121be3ccb937a305a501f41e8b2449771660ef1ca38d371a61e633d4b0e348c8d6445a8468e512325e60c4bc9b93f2cc95191326322b38c73061a96ccac8ff5dc6d07932a2b5bd05192a1b41dec891a26eca9127099ab0843c9199a1e63acb534ab8829e36899b267085ed931b72bec58452ce6281f47d8b799e628e1322e281a62e4eb2ee3040d2a599e6283ad3706d26ea5889385610698cf1c62ee26e64cbbab233ce11323695a0b0a8e5bcaf8c9aee61cb3a9672837c348c11ca52d612ceba862d4726e59d710a115929e1e44dc2cec5ab253c6d15a5a8678991fe132568a78eb1fe29e184ad3842ce368a316a19ea7870ab2589ca2e41b4c14e57d)
(k 8 22 0x13f644b49751911e2714a90ac869272ca8f12d272832ea59be0a552cef1820d989d1cd67c469c5326588b39b6a59ca0449e297ae214b079b2e275c50eb13ac586dca3ab616ac889f37642cbbb3221667c4dca39b3147664e17b41bd37c6db82978296a390b1bf4bc385777045dd9164c6d0274df66437c7906786190b326166dd96a06b37ae098a369c22c8678adaee0b742ca59774dc30cada8e1c12f6645b34bc1a69b8a3862aee4bc6da96c99ca10b3669b8ada8e2d2978a3b26b889baeaac8bb99534a2e42cea596939427472bd2b08d289d0ef1d61d660d4f3946f452ce51a5304b3bd216f6dc75891af6246b39775645dc2d660de52ee2eeaca9e2b2c88fa99159d994e57d0e5050cacae2b48b4b822a47291a38423454ac21cade845183097a7eb09671613d2b49710e0ab60e54e497969266deab22465c478a8e50d9504f961294295bd5d4cd)
)
)
)
)
(k 7 15 0x1692faa3887a7e08916633ccf9e21cd0cb99f6257d3854b0598cf3c47099f4dca79310cfa6e4c5e7067afe19551ca79a16241fea5ac2bd84c54f6349f8588708559591375aca30fa42833c618b71a4ad07087099a42c89172b0851cad18a7345882e458b82f28af94753c734f2a7e585895a4df)
)
)
)
)
)
)
)
)
)
)
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3.result
