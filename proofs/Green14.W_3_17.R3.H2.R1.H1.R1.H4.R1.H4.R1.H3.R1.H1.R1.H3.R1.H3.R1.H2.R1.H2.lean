import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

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
    ClosedState 279 (0x30001100000000400000000000000000000000, 0x8002049c00e04000020000000000000000000000000) :=
(br 178
(br 119
(br 126
(br 114
(k 6 11 0x2fd776742686443d61452c9c8574d89a556c5ba82628a50871022e42fa1e96904398aa088d046afa5f9d6135102a5939282ad8a981ea86504a50204b4afa2954b614c3)
(br 109
(k 9 22 0x20c7b8932844d8a71533ed6917e0c13025bd0f1d353c53c54ceb574ada6a1d62a6674304c2b1610e56cc323c21cc79a51827d8e984d372628419a91930ee09a30a548ca1621498a30a3ad8b193061c9707a2a58563cd2831e4d88f64c419827dafa1910a98a362d8f10e30c8f14f0971ee6dd2f3ec62ad218a22ee88cb9a90972d2978635ccc78c79871eea982ec972d245c539460ab0e61eca982b11ec981a439a9e43ca30cb97d33a6a5851d353d1b21ca10ad92229423cc11d60d78d337a9299d3040c998709c58baa366c0b72c28c32b63ac3264bc51b72694312c9beea79420eb33a5095b6441972bedc99134a34621db337a604a118230c57ceb01ab26a7ad2bc8418b984d8c554d2f15b2de478af8268758c58eb25d5318b5cd2f61c0e69788f15c64c53c5711e1ec87054c7b0ea4b8810fe21c4bcab1a61a6479ee09792e23c3d90653992a58ad9ab1a71ee1eeb596f3ec53d4b2fe0b76ac356508c515e878d591b52cbf862ad2c1852c5b09714e6484b8c914e2bcfb0b71d6629795cc26ca78c532223c53cbf9c33065ccad94b284b49469f8508af14f2de28c478af3ecb989f94f11e5bd4b1a61ee37664c6ecf75a4334518af09653d3f1d653830c7d94f5bc2de29c519f69fb4e0284653054b1b533ab4a2ea18698bf1f50f72fe4bc5f9d63666ed3f2b65084fdad2b6d28c396f0a33ad7d4e45fca796f0c59d32feb795d61c2ba53ca12867b8b79731465b816d674b594228cbf94f16d29e62b061f10dcb78508fb324b6ae69f85843499d1d6a58a794b61c6a55d272ad81a8c5a86294376cb8a59433dc5b98b674fe8574429ad316cebca10a1a4284c796262865063d4b2dec595b6f417d21db72966954f5a541)
(k 8 16 0x21ca58bc953272878a59392fc36673d4b2d654c2a65dd4b13550cc134c0a111a49b3a62ca794b2a627e54d430a1125102074428a10a99ee5dc655a41364f8509265282a6a594327c5b98256cbb15b18704288125cab11b54d4b0a1aa627ccd08f3dc6bc2a6a58a190e23c2a6a194b3dc9f14b26c10ea58f72acc134cc90692a66749c823ca192e2354110f02d8ca2beb697619d2eca52842f2518519865f85095329e31e1121428d8a352c77d4f0bca963a6c7a865ad770ef99d63ca19415a40c2af267410e338a34d54b28431ea59692d6a1953304d302e57d52c6ad753151713929654cb794315f36650ca993515b2d20628bb24d6934660d4f0c72362dd530a114a21c4fa8610a2a53f4bc13e5dcbb52c53c5c8a5aa617654ca793f1432eaa5a5e1a627c5d8af1dcf704b8c74bc3184296e5ccbf324eb)
)
)
(br 154
(k 8 16 0xb98a997543c2deaf8b98fb2beae818b37ac38c764cae98543cb7aa60d899234c858758f72b22855d43cafa9e051aee678ab1b657c68ca98e88cf2a6c990e0a31d66cc61aee57ca9b761463ac28c7d99e34d8f0538f743cc38758cf142755775e42e654c60a1e34c75992a5a4a0609531531595bcdb2ba384a111a878758d32fc142bab0e56c2fcb790f57cbe86788787d3044c85590f23c51861c304beaf25cccb90e16c8d036c758e116d8b2b610ac28ca0c133a36ca315f43c698e12854b4e45bcbb804a93d2dc609d636cc95bd5f06d8ab70c3f9770bb982294a31d6a581fe30caf12ebb8f73ed43)
(br 114
(k 8 16 0x11e156c5a823ec54cba94b070931314698498c99a66787d8bf11743c5b87ab481220f4c519a33c69a96146a7afa159314678b71fe13f2b65dca30ce8851256921ea582c2c58fb52d4f2a63126753123460ca59752ee6cc2de5ac7f17d16e5ad871616cd8b17519a34c67a622c27da828d80e62ed69146234c50852ea3664c53f1d619e3ad4b0b493f17552cc52ac61a822d230c504ba97b2b207b28c558c352d8b0a30a3296488b11526286193f4c4bf0539462962c45485045894629ce121662851828c8752cc33ed2f0e10b112e2dc348990124a712e2dc850fab4828d692de618c73ec216b4861a6231e75a8214605b28c52c9945cd350c2fa51811a5191b52c6197e29618f2fa6b59d2b23148d34c5f41754b2ea0c2af66784bccf1862dceb62c6c4758baae6d794350539)
(br 198
(k 0 0 0x0)
(br 158
(br 152
(k 7 13 0xe195b302b49a9574a997d0b48ff3241762fcb599a33c6cc879a6ad856d0f1f69f8b49415bca9a3602d92a5b87d85fd690ba96eb7a826d8c318e0972dea095f1826682de6dd6b5dca98db22e57cd350c1432a65b90a2a4604bf0da15f4fcba91b36c618c70c32a66782ea648bf18eb491b3352f)
(k 9 19 0x574305692a62fa31c1929f95310692a1e2ee6a4ba8baa4aaf85581ed9349433a965044948d8c10a509318628c8d15d14630d692fc11a5acbeaee698608d115d19a2364948d43c7d07590f7a446c34d5f2b6b49612ea574c90296d295d14e5d57746c2d2bb8cd2ea97a8230a15f34c5f90f2342960faae92a5d4c9052da546c28d5d505a909293943c0c8b26648d3182b48d6acb3a0a336c4684b97734418e618a596b15d5a4b091b5dc31cb4abe6982fa6d8cd18634c4e46521c5dc618d323413f1391948736c5a4c311464cd793f2b6d289f95b35e54c63a1636634d1b43c2de52d6918e346214ad93f15d2d2af8d1a1e4985f48d9615dc6395f21e2de929a654cc908d92f68c43cd3186a091e1693c22d27856f30205b9892b2d29875ec63969574a98124cf1b62ee2bc2149b14e6483389716e4697d584c114b0f71821ee52cc095936c7f4eb15f34d6918e3845d4c4b222ea0a45bc5a55f2eea59612b2be87593f1a62de304cf2343226a57514b5a4ac83ac68d772ea615a92d2ae992928b78c71062bc5f84996f2a667826ccf2a643cd30b717e5a4518bb3851b07597b2d62e6b0a7e1ee4fcb9ad25d4a08758e11864fd5f2a6979f62ee13f2be5bcdb3ec858c31d638413f2de7d95f36c758ca0ff0b73ecd123466866819abba4a46c4282bc852ea3841eeba99a5b86d83130430559302b4820cce8e12e652cbb1f62ac2ec368a53457b09f15e014d7525c6096e0bb2dc6d90a4a85d8f715e689d664856425c75992bb8c72a636c5acb994b45caf85ed7763cd317b18e5bc708b79d60b73dccd8192668d369434d9d5dd6950543)
)
(k 9 19 0x5acf71b62e6b49830b72d610e5e4db43c1732fed49716b4b48d996960cc90588bf61cb497b3622362ec43cbd99a3445a47f9b6c18668a130636cc8ae6af8bc87b8db3ec322b98db57d610469c25a409727e5cc8317317e51aee5bc6999e19318b1d664c9765c1d635251b069f9b61925a4c7819121d1b5a4bd9a6af8af96f08a0f191e28d79040b6643aee61a960cd5cc5dcc38a718714e6d8ab0e3977122d8860ad21b361c7baf6b985298f04b8873acc960c10e294cf07459331e6dcc3b163acdb28c0cf1025f4775dc204871b661a962ee61c4881925db065cd3f12e31d5f4bc31e5ccbdb2e12f33c6d4ce867b223e2b9ad23841465cccf1c204662cc33ac61461af6bb8f708919232e6d8c343c5ecdeadeac88d83356914664c0a11fde721c18f5a4d58c962c28ceb25d2f0eb1920eb36c53b6657d872de43d530468d49925a4c50d314608796936c4f8cf64c1426d88d19e51863c9730e6998aa58b48cd05a485324c54bc5f41d11b6c98b634c1ee6998363c60c69992a5b16a782ecab04086114670aee25c10e4fcdb3dc5ecba829d75306b7805db6e5b8ceaeeba8ba90a758db1dd18b5ec9f8db3356916f2362de63abe0e119a3ad771b6a599201f2dc2dcaf0578c30ce758a316e708f718e1ee52c52c2bcf75a4db3ec31c7b9a6a1828cdb1c22fc69862463d591794fd0f28617eaf8384a9ab22be61cdb0ea9bd30ac4b1e0cf1b66cc75b7a366ceaf2a59420c327e42d0f2be19e10a408cd18633aaca964681931462fd7733c2e6bb98636d4b2c2574af96b5f539)
)
)
)
)
)
(br 117
(br 126
(br 123
(k 9 21 0x504bf14316e316ae8bf5bc5a44bd432ba4fca589f8c585d574b4836aea29e2ec650f28c7134b686d1d431ca52841e93021d4a131c4b89f1462ec4bcaf1dc4fc9a8c382b8205973261dc3596312e4989f39610225cbdb06a587dc9f50c52c7da7e9781851dc4fa96979612fea99662de2ba9f8bba964d41cc5c9352dcbf3245bc9f93527253c538a13162bc14b2cc50db53252f14b1a62fe12636942a99c21690e62443f89726c25cbb05d87f126b18871dc25cb7aa630663c21c6a5631431260c62c56372c5bd732ba50a821415bc286505d12c663c0fea09435fc5fcb48b718e28d3f285230a319161452c9f991286ce96d12f1761ac650652da3a84987f10e03fa96c292e5299212e03bb4ea19362dc63c5b9432a6a79a616e28c2e6a19612ba54c9a82147f4fcc909914a02a8a50eac48814bc4393f2854b1412d20c914297a964b864ca1aa6504d32cc50c5bcb310d28627ece8a793f52ca10a919d5bc28d3f16f25d2329cdb)
(k 9 18 0x284918236af9a750c34c4b91b2d2a08c936c2366d9352465f80732de5ccc915d31c53a46384bf0b48a10a12d219c3da460c1afe5092350428669c9b1430f64184c97e6498e16f48cbf8bf1ca28ca70bf2862ccaf36c06f246c199239409913e428b78a9185574633241925a45718357ce12fc18a248a7050ac61ccbc8b30c1966c39a72fcdb2dd3f0619c20851525b45bc3f8db52c52d3927e53c52c64ab65f8ee65c1b5324c530e2de4fc6240da9618c2965041987b2c664aee30cbf21c28656c5a54f324282599b614b2b62cc519922966d86da721b6a797e4b81465282965044292ec18b3324bf32e3046193e03b8c53c624c39992b486dc508c532401a90a2ecc96d4b684298aa0ac605f8c529e398a792664abe07dba264aa60a11c2af86336a9f8a0a7229e57ce502fd4127eb18a093927eaf95336cb7025cdb0aa5b4438752846285085d4d6942a195b14f54c9f8674b6a862da50a8232633aa0afa2361af25cb78aa2955f0a114a35e6055f27e5c992142224b514f09958cbf31d2f)
)
(br 151
(br 146
(k 8 16 0x2cd773da775911772dece857b2632663a860b750c15ea18b725c54d6f65c50c9e89eb6abd8a797e04d8a918a3b8d69bd25cc903b99236c51828cc91c22e57712e5f82e462b2e0b565d8933c624708a91822d42d4b199e7ba961811bd30e65cc51fd1a7146c289962430e64af6a58ad9894f57d075465c9b16630c5f8d16245dcc598a5ec21c7b9c2a58cb86296d25cc4ab61754f4618d118a384b698754c19e2ccf72ee56d3f43c564508b70b316e5f85ec70a9616d204e5a7e54ca19971430c888150c59ade5b9922de618182cb8b7b12a58cb8b754cb693f33cfb)
(br 114
(k 8 16 0x16233c578b703b88d26424c2e8db5042bd3f16e54d0f0b10a0946708b71327d8af821ca915e2944b8989ad58c23513214262b19460c392e22c988c558c3124e46293158ca32dc6397e06712e4291203b8a79262b98b17e314b715e31c0e65b82b8bf10e24ca928c4482c64c8971462fcb709950c2dcc507f22415e4c9871461b135eb18bf1465b9526d84c8a3286314c337450c16f504a996e50cdb1ba16f21e5b94b15e50c9911230c16e4e54116a234e12cc14636c638b72fc16630cff3ecb9)
(br 98
(k 7 16 0xf613425c639323845085843a9392dc2fe4b8fb1364c87a2a5a503fc6492a24baa35a35a5188d2b21ad674b6872db161430ad8a8230ab89590d49b52b2784ce825d853c2d89616b461cd29595b4493246c4ce9610af234690bf0b30e65b830b11b622eeb09924c80ba54d0f5b4a921414b3fc5fb625640925642e90a14b12e429466484d87b1a428c1ecdb15e5487f94231c6d)
(br 110
(br 97
(k 5 10 0x2b6504a58b315b2c62c65844ca8254c5aada3164c424c4091aaf8438c750c1395dc6d94631ce1)
(k 9 19 0x6b4ce839182050c9723464498872d685a4c394b25cdabbad896d00f6305595bcadb8a764b08408264812c628c490fa0e628cb0b962be31d1b4fc5ec72c15e5b89721460ad216e31d5f50c1dc5f563306a78784da90e099204f71f31362a49752da51431b5132b191b00cd6118212a7e2c2a58164b715328619334a5b89709709260c8726cdcb5a2a418726d9113f29661d613723048d04c8a31249896312eb690aea8262518a915b29e0b2ac95e2a653d8b09720c850579ee2fc438ca2f652b7a0a975458ca588d05791ad88a921443c578c71d428c578b7ada2a5bd1b427a44d7f35e15f52cacb2e16353ca5864cc683a146b48b4a96a183e9431425484fcb1b665656d3dc50c2a452d433dcaf09895226c5997e1ee2bc33a7b99730eb68ee04cb5e6755f2da0eaa18a931c61c54c6956327e5d83b8a1976b78c48b0b1a4b8afa720b35bc614f0ac65a49c8204448d64e41acbf2a42a43129414a29e5058b35eb19530b18d7ad24aa861e85a49fb1a4e42483f8730924c89c9822a5d507d112205bd0951366f4448509430f4750571913129e9bd33a2c6193322b4a862866bd5f0b30d650d596b450caf9530b35656d214b736c10a20c5a54326c61cbb84db2e20c3397f0ee5784fd5b13f564bd8c497d4e4a196610658c5997e0a7b0e4d943152638304d397718ead94f46c5845b54f060c976254b0972963ed4328c3c64fd590ce85d35e60c9715e36e5bcbd8af3ed430db98b24ca1963306a796e7f832614a5d8a9296c4852d771ee1eea0a7227252d6128c6385d9853aa10e2543509f1362943488912ab099d1af23616a1d54112a6941cd5f4e4b70b71ee0fc1a934a6253929e5b82bd4b29e7bb1618b3dc4f8af16e7d821c7ba962dc6b54167436c64ccb95e27c6bcb09891362de2bcfb19d2045855f2dd43214e1)
)
(k 9 19 0xce8c1062daf0b76748516a025c5d8d62496e32e42aea302694c150cad8e10b19532266789b1821361526389507d3164c43047505a4c8aea5bcb0892304952dcc91a22e409765cc397712a2e42bc4d88712a44cb73248557c674ad84b9770c90cf316b19132dc61abe5f8ce8a918702149514220543166b791b2dc1465b8b7966578c18a32fc1752b2b7aa62fccf0db8af50cac8a33fc61850cff14632428c8d1826885b82f6b0a7e519c27d8ad9d12c657c12eb185b2dc2dc9517e2a656cb317f2de304ce95b2ea54c2ea6943d8cb92e5a49b1423055f32419228d6d3122dcff0a330c69c57ca98cb96ec58f70a998257c58c5a8afaea139204a52dc564a32842c6afa623262ea57d533ec226b79632b65f99e15b624bd82d24bb163ed5f18268a1e0d78db9f75d4b6ac618b58d5f0ce942a196e0b496f25c37a8643cb69ee14317e26c8d90a18b2f6215a533a09221450ca9644e8aea0a1b4ab7ac26481b95d4a1075172284c92dcc70ba97b58cad88984c485316b1abe5b4cf1611b631cc316138541)
)
)
)
)
(br 141
(k 9 18 0x18361cbbac61b6af95b50436c28c5997e20c4683525b8bfa1e629315044c4a196a3ed3f0c717e2fa5044fd8736c3148999e262ada9e0c53062d46da7e18e30cd98b550c5f85fa727f86042dcea98157c2dcc998d644b98d28bfb225cca30a32d257c639b6a18bf0a19fe029ca36fc458518c92dd5d0538c75cd4360c29d5f04c98e28c578a716e5fcdb0af9a72dc2dcb310628cbf4fc2867f8a18528a931cc383f8ff29c578b727e6d89f8ff2fd4f031485272674c4b065fcbb86dabe1fead869ccd95f4c54f1ad166a9a1e2a653d133740b35b4ad8db43c36c36c744b48c960d5d2b69f85b8a754ca781735bcbf9693fc6399253c69a8692815e1dc538bf2b25bb0666cbb8cf1f617733cc18166b796e5cc69817eb796eac9b62b26185dd591362a4b6ac61832eeb19b133aa095b036d87624b697f54d0f0fb192306604c485485996eb78ce8c91c2b9aba352b18674b72daac8d297505d5a4bf89f97f3265bcb49ba10a28cb50c9969302584ce9755dc25461ade7da861663255b3fd3d)
(br 161
(k 9 22 0x12303264c4fbade6dcbc96e9185bb0657cd39b63765a4b12b205fc991826dabeb1848cdd1ca4f41323143a9ba1ec729b649413d24a64b0606e96f60c0fe6745715e9e992b984f4950c185f32e9e99243472abe063ab228cdd24a3952302bec798932e2a4812720662ccc192318f65d6f03e31c604eb93d69c0b62cd7315cdd36cb74fc1bac49910dd27a305731254fc1a558cdd272bf85041bc62cb999d2da5b8c13749a9255bc374a590d26a5799705b57332252cdd21a9f83da2e49a92552cdb0a74fd4f60c29e4fc579ba34c5bc9f8af1692826e8b526a64aee2d210a2d46e9353249f93e09b21cdd85096927e6d8c71d134c3965cd7f32e0ba0409322ec6db5e78d7f32e5dc08231da55cd3f1810dabd8428b52822da645cb16d302fb97307e2ee40ade07e2054b3746bc396698a70c110a694d1192b7a6a918918d485b4d497348cb49825c56f16953d533dc6187b9592d215912abb997246648fb1c236c3ec634c08fb2464e4bf8b3054a465a45a45715e7b8af8631692722be295636ccfa815c952d53d16912a58cb0939564dd0548c74f4468b524672815d6f1632d27b8ceab20851fc2987d95f16f2be4b92a0fb254b54f433aac9d53142c64b8fb1695bc54a4a6496e30c3067d87d94b17329621c5996917b18a5857160cdd18338620c7d97329664827c9c82f1426e85d4b71ee64a4604390a29d3f2d253c1bd374a752cdb1692c60fe3757730ca30db18117326230cc488d5bcbd9390b48d65cd5905493960ca30634b4b6610ac18b6adeb98b9a467b8518518a110ab481424d8a921c618af57cdb026cfb13e5a45194e3ae6d85a986a59ba05cd7521c5182092a648c31b692935304ff)
(br 146
(k 9 19 0x35256459ac630c68aee16f3258319730e6d86c4c4b0e5bcb68c3862cf6993312c3aea25cae8b69595bd3554c10e2cd590e131212e2dd8f2dea9a720a116633d3d2ee54d5b06283d8a31426782cd35344bd8e15dc2469a97b312384a70cf1c230cbdade0418a73265dca333c61818ac79230ee3f99336c31e678db69d9752c2f65b4b7aee61ccb89185193d246cb853b4e1a7314b796d5dccf1c229632448c5fcb9b0e5f90f36c32291836d6911a2d21f4c9246ae96e9f86d8b7246638708db04fcdb1a25ec70a1e19e7d8d3246ae9350e127234cbd848cd319d5b4bd8e15bc674dc8b53223ed3556426ac584fc930bf2465bd3532e67832e4fda7326c493536c698e152cf70d4ac627a48c7b8db05c4d39925a47db2e11a709895753f0b4a7aad865cb72daac85cc68aba56d350b71824fcdc8ce8d118e4fd2317756c58d7d4e4ff0c91ee6ec1b531287b061b634cf758c33c604da9a95f46a4c95741892bab18c943c434d78c536a575234fc31ec99a717e28c56c65cd3982678c78a727cbb8bb99730e34d2352d4f)
(k 9 20 0x1710ff1826053d29e19e36c5986384d8a93dc9e822d23564dd0f71ba868d28ff0db1fe24c9e87f93d0b336d73374644434cf0b79ba6da8216a3746d8bf57c2de5f95918705fb5619251b3a2b216d0d18530e629ba9196e9f8a0aea1533dc9e8cf52c2b2294468b533c5b4db0bbb266985a98e1b62e62bea991305936c72cb343c2c6bb95f34cb707f8db4fc346508d13161fe59a1e34ca308798f2c621ea98af2dc2deac99d21e54ca58b7aba918a99732822bcce825463ca1166a995b43c2a6182a599d6245656d5bcdb15330c48c18659a1e56cbf1630fa674c70bf92a1746d8b727aaf85186d96e1b62c624cb70f72c252c7d6bc142c18b714629616ee58c1ae62beae8c748d9d05b8e12da15cdb2ee59a7e1ab2fe2cd8915957412a46986073246ac93f2c627aaf96e0b33129f84fd892f6a59467f9ba1b610a1b65486d8c32ba4ca1e2bc2ba2ba9f92a564b715931cc50a714625c5f8b719d1820be1dc0185cca721c598bb8db1666083e8db2654b1a757cae8bc8e68b9bc2c796f54d0f18e0ca58c1946d8688db1a660a962c6ae9533dd35062a46384a08ac86d95927a5b8bf1126e85b96a27e5646e83759d28cff39539)
)
)
)
)
)
(br 114
(br 127
(k 9 18 0x1bb204dd14b2c62d46e9862cc26cc70ad851a8653c1763857752c0f49e97eb482c42c45c8524b8b31521fc8593d5f40a31667097e31cb50c318a30ece89f96f5848d041a8652c2c652c7d1632fca93752f0558be98530c678a597ebd8a584f4bf30c7096a0b90d2a581f4598c348c5591a09197e33d4b2d4a31ba9c814e59cbb8a33aaa59390e14f57d10f25e1f60f53f0fb4f4a18558618cf5dd4b0e118a28cbf5a456c5985998629c5d8cf18e5a8e6861d4b286ce89f8518cf52ca1ac22969c91a286574bd843cdb11a33ca93751b036c5f9b12eace98543c3ec5f8709771f6a593d00a45994f2c45c98a33453c29d9d18a70a5eb4823625c5993126a6297e17e2cccd19e46836c9790211b36c5f88d2a40d42fc9e8cf2a4a33741ba4686eb625ed6105bd9722eb482366fceab2e45d691466ea8612f1466ea724281f65c98e27248d7d0cf18a0f417ea7a5e25e9f8214918c73ed435a44fc978ceab25849a9392864682fccf1f62444d8c72d43222fc58c54a5ea78d29631529e89fabe33aac861caf8a94fcacac214612e294498a31362d22b95f31c28c9795f15e5bca950c2ad39374b7)
(br 125
(k 9 19 0xd530e1893f436d4358c3542c25b9563f4c3ade5748d8a78c51832b20a72ec5ba86bd8c68bb060d772bc5b90b57c4b80eab598f2bc1a4db16ea1870ab254d6f053861abe25d412a616eac94f46c0c515e124a70af1fa4384788a618d5097326374b48c315e6d8548a730e1fa146618d55dc5dd692fd4b4bc31e174449aa2bc28cdd059dbb0d261c558dd2bcdb05886756f12e4f4519ba2d4990106c8936314a09b610b5056716a28cfd03d16a224589aa46cc706925e12f6cc598a3246b38614ab18a67406a2cce112e978a3236d497e9f826c5316229c5f824c4da9e54cbdb0e0bf96b504a986a55857cb4b222d41265f8b314ea59536141cc428c31321a45498a1b60c9afa5a4db0c357cbba967bc9a9876741fa3148592e61c47818a2049711e29c5183149314e43a964c49e95904ba96a9986024cb7986bb89f94ea59872fd2f0574b49756d5412a62a69796e0b72ce5f8d312f2fe644c2857cbb8863154b2a65649e93130d1b05f8b31b44295f1a617e42c6188b16a34c9a85f8d32348909f97e2dce10a093f2cc993550f)
(br 105
(k 8 15 0x175311310875a4c395d31c4d51324642c52cb79af30e07f2726789ca4630e57b160fd52c9caf20c712e91a8604d30a674d50cd46d3108d979262da88d858c972dc519792623f8bb9692f24c587051a964f59d2fc4f42ac5f97b2721e88da821631fc5793d50c28646c9ead22c6a0a625c852c9916716f29e2fd2314b12e46cd6b0aa0825c5f9462648d0991523be8d8a5b3a6788da626282725ec6b01acaf1fcbd91b59c2a4c533a4c825c1acaf2654304b9062b236c50421cb09a94e56733a50c9918d27a36ca90971525f96e6ea2e0b3504c495926a54c352a096b2ce0b34f55b2be5640adb12312428d521d3153ca9a360b797559cc884d504a995b3f50f)
(br 109
(br 110
(k 8 18 0x5049f82950b0418bf25c9f898a1e12e558a72dc31645c6291318eb18af21e10f0fe31db30c714eb18af4fc9929697806920c9714a5b853cb714115f43d8b3a62cc9904b8b729e8784386931cc546c27e5b8bb0b19324bcc70428c0885265632968b82051727e8da860b746c57850d172ce639232264fd390b194b0a52052f19e29e9f89fa860c48c52b64f56327e9794342c918598ad95329e6289b2168794623607325c7d14e20c4fc50d1b264264408f627a674850262d898958c579534bc5853f12f09945d43634584a1816ee88a54bc67a3648ca306292e2bc44c5fa362365185f90a2dd0f2a4226d29630b4a9e8586396922ea18a90992269c82ce3fabe15231d4346c89)
(k 9 17 0x1673069f93522629e4fd230a717646c9fa961673023845ba7e11e604baa964d4988ce98b26d0f13d19e56c8d81363151708b873152c297e7e8a319ea5838425c23cb315b0ad92e4886931456cbf3f433c64cc29fa1e8c58ad9bd30a628b34bd4b27a87878cc98bf52c5653948d7d02bc9b1728b823c43a9602dd2f25c9113661c3483d1c2628d50ae95b16e5659730e54cb343c33a30e0f50f4fc29e87a622623f4429a345c26c7095f4f4041b0a7e8e78d526d1752cbf10b11717e10b6753f3f431e57cfd2a6ba860c6396e45d4348d691b329e1664c42c65982ccb1afa334a725d2f01f4973145c98e18a6782725c89b1fa528c512f0c55d46aa6218e52cb19312863f456c988adb4a3f4a18989522c4c511b07e95f294694c34bc5594e4ba2e2c615ea582dd691173149f8cf04896e598314b71aa98a365f8628b189b04cb526285889a7e8a785da961fd4348c214fb91b1c218b30a4bc850a3162ba86795b2464c98a26c2c61643495d21451899030e97b4a65d632dc4d9660910da4796700e90a3266f4911325989b1a910a352154228d48da488590d68976a4990d22a4c51832de0d43689a7e8184fd0fa264af9aa87822e5849f96e4e47e8c98cf28659c5493f29c1fa978c296161cad811e5ba5e56c911852a4c50d9ac24e4316b7a5e5992e04c84caea2a4973144bc419752cd0f42d41)
)
(k 8 16 0x2f62fc54c6e97b17e17b6741e8dd52c5aa7257c28d1b0891022a4c883166ea7a2fca7abe97829c6298622c59829c5f89b0fa22d8b15d04daeaa093f4c41524989b18615226d3f3143144d96630a2cd5346c29c348348d2a5e54cc50a73aa3142346905386946d3d10625ea9898ad6c493528c504629530afa7e58c675590a70ee26d412a68d92308d28213f282979325d4b32dc3348995f2a62fc488898b3296675350bb94128cb73550f0a718a27e57c9785a4d794a4fd632fa0fa26c7e89911ed992e0d533451a462824d45042acc527a978d543c2869788913d21e4d9132d44f427e4f4994bca1858cad93d4bc26d430be43ca33740b496337462ab61ba5a49fabe2dc6bcc5828d8b29c58c8f16331459a8204b95f6258b18aa7a5e1234fc9a95335425e335412469c99e16712f16a679431faa0923063858cc728d2f37457c478fd2ba3550f30d0b)
)
)
)
)
(br 112
(br 127
(k 9 20 0x12a2d2c09ba18e5494b6241549e86e8fb01a90d1526ea8656c2545a88752c3ecada7ac4a5e0b99922d4668dd1891762fd4b28cb7ac20a51b628c9f98952cae90f0ae87d16650c610921b43a8b537539057a1e27e58cbb1631ee5f8b30aea7e564529430ae86d16a9f9352b250cfb04095d4fd0f28d250a318a2ec2c2494a19925984f5631462ccde88bad25f8c7050c558c24bc5498e2ba50cb31f62965f9ba8d82969793928624c2c663c6296129c439392361dca30538ab28c879526e8cd191028c578ae9f9929285a4dd0a50ab3745a8a30b4a2e59d1b52c669250b514a16746c51963375392fc2d4519434d4058d8b35e1ad2f2ce50cdd19a6d9353dc13629c7da4a2949a87d9125d90a0ae5a43255f02d47ba86c48a18af21425442842946b085758721e0d2afa72152674b08a1a728d8428a929e5f82d28d9630af5bd4327a7d9ba12f13f58492a9e4d49c93d05a8a33ec7ba861762725a53d29e1563ed4357ca50cd25e3742a45d9f62fc8918719a2fc7d8912ccb7)
(br 123
(k 9 19 0x21e9c836d4b31a1b626db533a03ecdb17ea5b22c29fa0508ab36d4b14b0c628d4f14b50d251252964e53d1610fd2d64bcc2a8254c5cccda861932fa504d34e433a1422ac5f852992316244b5614fd52c19d504a59533f45b99a1413f55d14b06d88f52d392869a85753d07da5e5bd4b0db50d252cc4e442852d853f46693d0fd03d86727a59a961461fcd31632967d8d60558854947ea9653c6c48b8fb50c4e53d20412f50cfd1394f417e7ea96b982cd4114e4d49293d6d42964d4da9853f49e925575771aa05e4650da1b1204368b1614cea960db3247d8ce94226c36a9799d2cd4315d03a194ce8a1504194ce8c8b0a529fa0fea86c4a7ab48578ab14e28650415cb51732a687976069459142ac9412c62ce312c390f54d3929e58417b2fec4ad24e4b0a865182154f27a3022f6b196f10aa18215436747543e8ae9a50a50f4750ae9a521e3092a19d2ce50ca31af43c854e436269425442a72b99893026d5612dc1432725b96b2143685d8a313e3e853d410c8adea18b9987362505391913626254b14157459053c979f6644ce8af2cea095329608514658c2696e5ad4318416e2bc53a8652c69354dd09794328c43cd114e1925b9691fa0a32ac6e97e1462ec559661fa4e4354929b710f28659d7734e36e5dd8f2dc324374649464946a831259a9643c2865d9f628db70b98fa284478649592ccab0519b71562ccdd28243cb704d9631aa1edaf1465e4c74bc570c796b1730bb99b31edb9467d9af0b52cc26cd798e5584946e966978da272584584a512a2a41b45d90a2ce3ec4bd432c22aca30bf8a32d252ca11792ac6485b49b02a942518853ec15652cb48fb58c58ca3286478d992f2fe102518c714a2aca70a11925b4b48fb2ccfd0651425b4b49b5334574648fb2969e8126d78a32ce878508a33ed2536d3f)
(br 105
(k 7 14 0x2d28d96f2ba1aa1592bca083394b2a614cfd07e95ea185dc7e95e2fcc9a362825dcb589f26a6a8149412dcb302fc5199352ca79533f4b58ce8950af2cd431592ee2253d5a4204b58db04a8334f4b491b0c387f4f4acaa62d2574b18b793d5854116153c0d64a8bb33aa196e0b7504a194b354dd45c2247e90d035451aa657428cc7ab2b385b9429c94f26a5a50f)
(br 125
(k 9 18 0x18b1436dc5ecb48fd0bb96ea19592a60a52dd3d162b78a19970a1aee286b395f16e6045dcb15bcac8929614f4af0b72a6c38a194603757b58541161564a9a362ee2b269c3586e8b328c1aa2a45a9ba22452b0e2f6314b4ade1764594e32e21a59816ac0a4a675770a7302b48dd1252c4af52c25e7e8bba963542eea5821c53967236a595e22c5491236a4bc8d85cd7717657c65cdb52ca5053a5e25e618d51b66e85dccba5e46c6dab211b1fa23cbb15236d530604c997729451a965ac6aa6a8782a628cb732e0632ec518af61d6929636c5f814a5a45db6661cfd1aa3750f53c354519731591423245298a286af85885590b3465184bd5f5cd0f05ccb490d21e97893214af0ab12646c3385cc85a5e59825e3550b1263b8670c90de5644994e51827c2cd2f2d6928d505ac4990a234591427e96a15621629ca310b58ca92fc3f45386343f43d94e5788f4bc326b388f25e8782bca70e623c59d0f29e58ca336d3f)
(k 9 21 0x169624b085aa7214a27e4d827e3a8cd1b424c8914a508518cd2ac284b50b52fcfd0ce9614bcdd0c2abe56c87a4a0b59ba2d53f25e54c1b53935428c15b0a14fcfd12f28cc931c92823d2f10a494af0b4ac6a78c390616f2bc6397e0a315231cb7a5e2fcdd0a08b71ba2bc598b38c711e3145997e9f81422942c63b89c966518529522bcdd19a3f4b71922ce2bcbf0314a12cea793927e4f45798e97a360604aeace61d5b16e5097d0c295b17eb3a964bc314478d597f11eb38c70a12dc59c628ae9cd37a5099128d3f05298131cd29871362ba2ba50a821425e55329e10ea58284c70fe2bc5b889063ac628c8f0a359d3f0731062cead85298e5a45cc4994f2bcbf3f407eac6daa8215b146b3a96868296c9ae66d53508515b2be2dc575594e48d85b893136214142129462a55329e32ea59ba8785a4fd2ba4e420c2cca32de07f1227e91b14650c9c91ea58b198914a09b50426c1425191ea59fa4e4564a7a6a8784f4732ba21e9c94b0fd15e8d88d90a2964f4a916e5f8638a093d29e50cb18bb2dc2945b8952bc2dc878652a443c5389314b28250c4995e2a4853751703f96e272878a08a0a722241ba59d392ba29e2f8892dcc7043ca794127a634b717e0c259cc73751b44cdb15f112374558224bb14629c638dd08d90b2bcbf36c17e20cfd2b231c448254629466e90b43cc3)
)
)
)
)
(br 110
(br 127
(br 96
(k 8 17 0x12a4bc1fcdb06dc5798eb78bf8c34e43ed7b17728c31c6ec3fac628c8d9b615f2e68d96f59c31c316174d690d5a56f0a72ee2dc64cc758c2dc519f69785196f2ee05a92ee187307a435692467ba86312ae8b485bcb194325c918b78b321e58c31d4330c5ed5d4e55907f15e2722bcb514613e50c9510b054bae3ed6757c50c28626cb32ba369ee136584af93923650c548858c490b4bc8d95f6ac21e4b86d09b0ea639f621625e50c9b142b482bac48fa2c24a87528cdb09504f92a578b508d92aaf8852dd3f0f71464bc208a916b2c64c41366395f0855a54323614358c5491b4bc50c4d8a928c25c26c4394643cb3a166d86dcc09d51841e8770c721e28cea8ea5744295f2dd4f04ab4a614ae8b50b530a2356318f2c24e4af87d8a32a428d4336d4b)
(k 9 17 0xc387b87b95642c59a7e18e61d4f0b485aa7e42861c6d8fb4fd612c656c1ee36d6316931d4f0629b65ed4b4bc1692bc7b9b65ec5a8055a5e4f4918922d56f2bc2ce308b990b4f4bf89e9672c27d8c195925ebd8c484d8834bcacad216920c9e95f1f65656331c2bcb19693dcb7186a186247ba1e5ec5a8559522ba14324613d6255f31c7b95612a214b32dc61a720cf2dc6d8bf0b732410e2dc978bf1b64297b3625484395f29e4bc3ec5b99e2cc2a4bf2d46183153f04fd6134a3095d25459ca1a7253c0572d5432ba9e92f31d1b06298929e9f8214b74f4674102b1a9e2d29ea5e085674408592f6a5810e6d8f72146242e83a8b725c36c8529640a860694b6ae66048d8b98c725c4918736e1d43685b8732d42862ddb1214814fc18112440a7ebd8d897b041a865ec67992a5ac2055a86c89a921a0bda869fada2f650dd91fd2ba12ab888da62c484bca18c71a55ec12a1958d3ce5ec429029f9810c952d6118421a1f462ac64fc1872dc459232ce64cc0a7eb08b69814f46246253d29eae825e2fda730e59d8919e5ed4b0830a50971672dab9a7e3dc8d820c3f88769cb3a966d85298ea195212e0da628a917330e1434fc4bb4a52c15c8d8c327a4fca58b319e5a83698ac49422861b450c50d8d2545a834e61cb3b12a5943163574a94e4a3)
)
(br 173
(k 0 0 0x0)
(br 123
(br 106
(k 8 22 0x9314e13f0c22de53c9c93f37a29ec396921e4b8358a715e4e48716a5747d07da1e2d4852dc2bc61cb489f943372d284915d0e40be6d89321c6bc378a324653caf2dc950ee0c5b1a2e82bcb4a864fc9c95d1f40cc6d16a16e2d48526c1ac2f8871561dc0bb50ca58822ad8b1432ba52caf0da4684d89713e564a998f21e53c3b94b34c28c7d85bcb186db4ab995929e52c9c89c94b3123589caba4d8674b3a8254ca794b34c4e45389716128c2deb998e5ec5a88d04f93669a864c80571f4539672dc15d1f4429b64349b4fca9862c48cc3ace5b89b4e4bd84da962f60c22d4db88715c538b1b161b42725182d97657812a5b8a716c4d83e9461b43a84d939214db50cd1)
(br 151
(k 8 17 0x6098d15e5ec9c96308114b3266345656950c16a4cada10a1fcb72cc638878af16a2a428653d8b15e5b8bd8a1166296a19825d8b18852c25bc1828796952c9e939064cb1ad2a79af2c24fc9e80f442ab21af3eeb1a9ed296e1821fcb494f1411b34fcb765c6cc3bad88c68c9946b9ac609b06ad28368c764c18cbb146b4826d692c631d6f296a189f82d16f2a68788698e21e28c3fb1ab68a184b90f1944284fda531e53ca994b2c63e828c428ca538a12a4db0db0d115249831c9b1524c87b0549b6284d7ac612636c508b1adaa98a588d36e36c234af0fe2945a9660fe2bc548498fb2145cc4993f2c65a8b32dc6949f853d8934a78d6305a96eb497b28ccf1a52d252c5a4428a315e10233c5d8af5ec8d08511a5ecb196f5b427e3b8a1020b4a1b4de8811f44b95207a25c372609d52541329f8d8ac62bc852dcc9)
(k 9 18 0x36da55b4c299d1693c26053d2e627a5a4acaba2baa98b69b553c182d28b6a82624a7813236d2326c548fb8435773aab98bd9732ce2cccf14136c26cd98d29bd10ace82159d2ccb396d48cb74fc5ec2465996aa5ac23960fe31c438816240b6b7ac21531f6504468b0a460f58d03086ad292a0491921e9b11d45a83ec3e8a70b726cc70a92a6c6821a26cc718440839b1a4a84fcc7152125d50db15e3286d8da0a9296918b312e5a9320a08b66d82d68bb121b63245d5a41bd7b16a48c624c5ac62de5eca58b32647b0b31a6604a58af0af0b72ee1bc9f94b48c4f8b1a2ebd8a586c49948cb52140bb694428b32dca98369530951526387f01e8df8b76941c92a2d63a84abbab49b602906d9596341e8b525cb9ad28b85a4db2ee3244fa9617636c2c272dc3362b782ec9f15ea597348cc117f29e34a64c5d8af36c2e65b85297748c5b45a4b990e0ae2154f36d3f0db2f627ebbac651a860a936c4a859ca18b394336c8526414314a25c329b6092194d32646884c952050c5b195732fa6086d6346a4b38c4a7e2d62d634a6d96e5b5590c132ea58438548b736d5343c10e58c4d9b62a407a2a4db06d9a626c50469a864a93228624c3f86d0fa1c30f66d92a6098e0c3aa658c9fb122ce699a509f9675cd4328c194564565a53623266fcbfa86518295432a6c68c69a51b134aa196318b286a9836ab2b98565a5152aea4608b1665b85b9890ba4d8309460ce89216e34c2b96d43c9907f34459c598ae98934ace8a928c8533d39)
)
)
(k 9 19 0x1b6a196b1820c18812dcd3923192a182a4698b736d311aab798705acc14c45bc178a350d632ba2ce8d84f9892de0c92553d0c556421c4d897152152629b612a2ac5486d28c48c538b506d897156a196142c549820c136caf96b025c9b1466d96b42c1ccac8973aa629aa46d3f31c05aa7e5a4b194b21c359aa18e57434c17134d4f2d54b46ccf02557b18a5781790b28c5a83e88910b2be4a84a88330e20450c61b1a518b518f14a428449591462d4d50439925797614b2d230ca304b8a75a461ca30a52a4af36c17b46ca909b18a2ce5495e1aa52c4f49f846a96bd98d2365a4bb33c05dc9895e64a8657c57d4110b2f628c9eb0e0dd90a625932be05ab26c3aa64f51b5a457c548972b22d459816a16c5f5dd4305ab8ea98b488316a57ade5ba5e1aa0aeace314d532257d3f16746cac86957336e36c5ed594bca98b382d4a72ee33a0c625c5a8c51529790a1522d49933c618314a936c1b630c68a5e5182a4db3043146d9aaa58a98f197b30c1a4ae99e0772f6b79690db1763065cc64ade5a4b3abe54d2f4f50f)
)
)
)
(br 125
(br 105
(k 7 11 0x2de1aa6b53126a574163504ac93d2cc30cc12628780a9b269ea4a8796133c2e44c84d8b933c26c6798214b26a5754f0d28d7a964f4c15bc50c63cb5a9e61d6921e14116e4f56f0b1a824950f2cc43cb39412964d4cf36cf7)
(br 104
(k 6 12 0x13510f18d62cbd9b709f9436dcbd98b28c3691a26ac8969033d4b6f4b514b10f4f49a828c578c54348593519421a97b222fe053c9792e7b96f50c3154b4342be978a31433053d5a43dc9a887324db)
(br 103
(k 7 14 0xdab68a5935282bd836ad231c9b2a62dc1b4b9059c62462a7eae831d3f10a2bd5f2b20c9574b1a6a2ce4f43497154c2a4b48af52d250858b72bc2fcd78c531a54a5e2962a46389795f16314b2a63dc5b9368784198e9e84bd4f27a869826d91b)
(br 109
(br 99
(k 8 21 0x1b14fc11225c4189b17e9f90f3f45b83f53f354624b796317ea79592a64349893501361f4418aa3dcc109723c5184b96ea189f8d78b99811526253f1fea1a7a314ae898a6a2c60c534ad485e4b9b263225498d2dea18a19a757c2c45cd912f2625634fc0ba6bc7dcb795d154528d298a9fa9e54c50d353f42be54caea1e3fc64d4307e8a9302a18bcaba9fa4a5087b87fade58caf858cfd0b19626a9594fc2467e864c4ba1a2d6b7a86a795305bcc9a868690b16e98850c85982312928b74f56905753553cacafa05c8c116f2646150c1fea19614f4ae8674d68c99a52bad982aada58d3f05b5cb2ba9f8bf53ca99fa14f286b19312ba9a80a7356c995d2c67e9972be9f9592a627e5a54326a9299205f86a27e1a4ba96916e5285514f2d22e65fd3f31443caf93f6742e65fcc6a7e5bcdeada7e8d28c997f286b18c18d55a42d250c50d6f16e529ee868b79614f541)
(k 9 23 0x2d20dc2f987326c782f8b618730cb325c0b67e952a5810c418d387ea96564a326d3f05a5433f49e98716112e2d2928a92ce08626caf9fa9f85198752caf0a1a6a2a413624c47828447a96c295d25c0ca10e5088f25c4981d497102b99634fc21cc7825d3f2c65749a9430de4da4609723c378a09424bc9a9532ac584a181a46510e1d53f09193662c9729c1a44389708f0be25c9b19242842881132284a996613f05edc89f82f61414b27eb194263c1521322f8a514221aba8cad28a5afa4d8ab01b4550eaa59532ccc10b69bb11ea18b32ba4d4a795e7e8a192307eac61720bab196150c174ac9412c24d860971286a7a7e61cba8b1858c559fa26d3f15e4f49a89fa9eae94621a27e53dd530e29653c53ca998725c193624dea9e518af3f45e453d0385090e4b8589d537657963097163346349bb28d435a4f70b795d1820ae92ea092f29e2bc609fa1352baa78af25e51850d7f25e3f4a7858d432b254ca79821434bc50d4f2ba51828c8112a2e4af5a4f72dc0c31665a423cd3a7e4b9633f40b7ace61c599fa4f53f2965797e0da42c0588c915642a865853f30e2d26254b1851666295d28c14a4c5432a44c53509f82c6cb9674fd432b251a4a2c652c4fd25304ff02dca91671b32e658d3f574af8c11692de5c435e315932c69f98353ca98438529ee19d13631459b2619c2cca991e4b8a98832ce608cb821c59b4ec189328d4b0a59531524d99d069ca992e3dc60ca352d851532cd353f40855a49f8b38b757c54854aa69e8fd28204184316630d971265bcfd01264b877182b99531b3136304b33f4f752d2f1811690c92d23dd3f5749a83265ccd398f65c326cbb0624c971a72beb383f49715e27e6bca926a7ba9626a5b559097166304b4aa6928504b315626a3144c89511e518a096e3dc194c13550f)
)
(k 6 13 0x1fa26c4a93505892550c9a8564b594f3049f92326c50c7e94e5d8a9891a822d42b29786954326a4fd230fd24613618c3791a608972ec990ae93548c5597e2865b84b94f2962341411f45748511a3f4972dcb9)
)
)
)
)
(br 127
(k 6 10 0x28659d393625a43052f14f29627e53d6d15d27a52ca91752ba4e53543c4fc1823456918e346518850c152d431432a4c9)
(br 126
(br 105
(k 8 17 0x47b1ea594f28614148cbf0a1a4653c9b11728653cc11692820c796f2be8d8a325c9199301dc348ab64d6f15d1365795f17ea08c58c996352cc0ad218a63c5799350c286919af3261f52845f8b75a54f14b18e12ea18509662dcc145c0baac659ca7a466f4b495b5041425e464aea644574b354c48c5e432aa63265aca0ab69ca1e0c910e5080d28794257419453cd78332845bd5352c52ca7a86608b795314f22ea18a7a82b48a58b7aa650d2314b14b59c52cae843a862da23cb19695056f0a12d22baa097343cb33dcdb)
(br 133
(k 8 18 0x5189b14291969072daf6453f1232e25a4b78919a52823763ca6757f0cdb52b3b66282b1a7eae8628b38972dc48cbf58457438e58c6498e2fcd39874fc08718ee3a7e30c5facead871c31d6315e5a53f14eaf8ae858cbfb525b55b2d28b806298e29d3f0bb5a563166a0857c5f8972ce9fab6978da96b2d204289b28c8712e0a32c648ca11ab314b715e142538918af12658cbf4fc8b8282538b717eb1a5ea7825c418b197ea086503d88f2fd5f15f1872fe80cd9ab68782be5e53f58c28258ca134a2fcd3ab66152f22e9c818248cb195d13687a9e9a8af9692c60b4ac625c6198e4fc57a5e53c5a44ba2ea18614c8864aea59c574649661429c96943d53)
(br 135
(br 109
(br 89
(k 8 16 0x1426a461cc90c9322694b49872c6ad859c8b92f20c25c5d8c1624b78419420ab2444484b88f20c20c7b942eb821cedb12214a3058d2f32e8b8875a428c4b8a110e2acc952c31ec99850f719130a3dca119121da72de36662c0fed98c1285670c2b1e5bd6954c20c558419425bc25cc90a12fe326c39632de575534d424613214c978a3156509a552c14ac298f2f2a986cc43aceada722ce5bc20cd98c9ace25e48cc9b164e54b0193645873aa66a1a314da83f8f728d6307b99164d6d1a91b320c9c8f09395b4c396356d41)
(br 95
(k 6 13 0x2d25bc5a45ccb39a92c65fd3f2deae8ae8b596730e9fab62de58cb591b03d8b730ec19672469fa9e1db48cb1a6a17934aada721861868b86188359c3b8a798f5a54b)
(br 98
(k 7 14 0x519832eab19671832dea7a462c653d6915d56d412a629e0ee4b88f0a90120488febe8a108f32469c32aa64bb0a0438a128c5da2e0a353cd992e146b3ab65a40ee59ccb8d9b26478282b3917214a348d4b043a821233725097d2822645d0a128258a7208730a5fc519a52842ce2dc4b90a0dd4108713625cc91630fe28c588c95a53f)
(br 71
(k 8 17 0xc12445e4a315250415d1022e8b4b5eb184c8c11dc304870c15e46513f26a4e4a59532ac22e1bc5ba4628c122a59392d22142a6548cabc92e15325c438c732458cc29e12de57428c37e8b92358c25d5f2a624654cd399d5bc54c418bb14621d6752c15316c648a362c1064b89b6cc69c51ac69795b16332257412e28c5886a3a258cbc9a51a445cb388720d4b53c1ec48cedaf262c56da54e45a416291897154112668c712e15c4994aa089189316958c58d894fc244b185d89752c9c94130ca1)
(k 9 18 0xf6169624a314a0a9963302c49460c110cc321c53cce8c10732e630cb7afe2b64fca794608e3249c9411869792e0219231861595f21cb18730b1a7e54ca7941204c70614b48f763d4b29e58c6484b82a632b5e548b11562457917f2d248c518ce8de0f729630cc105f2c668ca305d18228ca921c53cad98f25e54c529a50a592f54ccb96d32452cb797f29e4fc7b91721c970608aa1cc368094368ae24c5290229e58cbc8bf92f2acd78ea6384bca316f29e54c2b92e2946b4a99825b9420b49930f648d632dea09530b7aea2d65bd4f4d464cc29231a514658cbc8d38c121c692a6a5a1a4d8488c116214f2de58d410692dea595318e8685cc1af625532e6b78795892465d5632ba9a89181ec9712258c518876144d8608cd0750ae518bb12e348b3aa6a58d48a596f2d2868d4b3a5b5411b334a5e428c4890e9c9423b80d8430fe28253ca5a1a08e2c486af214b25e5046cd3f1cc4354f0c29ab65ca998722ec5853cc127eb589a93f1624bc56c6092f1db29e5182b8f64b89c94f27e5baf20812942696d2f227e62c756943125185b08125c61860d532725045053f0692d653ca0ab60a325c5731c3045289734e46c9321c4fc52d810a910e3189f85f2462641a962b19424184e4a795325c41963097a8210621d4b2a6868a78730be19453ca093f31c26a1d4c76945b84d87763c12e46cc715d12e4985f21c29e504c710d1fc0926387f2dd632840eec78bb59c89)
)
)
)
)
(k 4 7 0x29e5f859c8697e4c8c114f14e5b8bb)
)
(br 141
(k 7 13 0xa718ec995f0d98c7504538af4fca9943014e97ad22e96118a2bc192b4a821b35053f53c0ce9ab57d832e65a42ccaf4fca797e30a2cc3b8619464fc53c61ad218b18630e9f96729e4b9692fd4b0558a558cb994b2862bc28460a9e05995653d413220a5942f1b3ab48a594f0ca2145797e0c50b32c65f46f4cead26b45a591284166d59692fd4b61517)
(br 123
(k 9 18 0x1562646146085d450cc2932918a59825a49b2ec246a08a72dc61cb8826d3f29691852c912acb497e058d2352c9c94f2fcb902ec7758c4788712225c1dc488478870ee4bb0a29e6bc61463cdeaf2625873042c64d8350a623c53a7e08750c3985dac6b482944ba5e176b7aa61a9284ce9b5024c6517f674a111e29c519674fc29c5885cd9d285695044fc7644d37a1b44fd6d02053f21c398b10d42c2b688a5a45a42da2aac657413225c272c2b12312a99694bcb3861c1a953614b4ade4fd4b284b30b193f5fc09f96324466afe4296628c434598a133ab480ee2443223b94ac2a5e01dca50fc6089711e97b264fc2c6978a711eb4a960a5284b7aa6558c58c8969282326a593628211750da52f252cc793f13f29627ebc8b4b1616f21c8ba864d92e06b15d30e2bcc794b214b7a825a406a1dc52a8252cab2a6598c29910d7ac6a089ca860812ba438b314b62c52d635bc6bc35625c8f0dea59732a6c78ce8c115d13663c43b66286575db0875b43565fdaf2f25b5634fca148c48c21c286438751ac970751ec12e35926126204bb14628254cab16f31e4bca787b14c1cc26a1d4a112e214518fe2940fe50ca99355fc304aea7e438af2cc28654c9aafe16605f61c4ba962e625d530509bb2dab1a869784089912eb78795692965754f15e3b84b81a84b10e4293513230a0d4a50650872041a89714f4d40ea0d49718e5294247848ca78ab204ae98512f2465049a851a9ec380ee97a9631ea093f75450ca79415b4a7324db)
(k 8 16 0x15d2d20b376cc583b95e5a56f06297f18e918b317f18ead850ad214251ac6a093516f04d8b714220ddf2d24bcada82060b2691ac6a785a56350c0c10eaeb9ab2d214650d8f14f156bc8b790e4b86f49194353c0a18be3564792e3465cca18fec5850c972de57475434b12a78b63120dcb48ae989604588c2adeb1817c972de439420a125c4384b85089753c2ad2f28c25e5f428c4bab65084788764c1762de63ca792e4799348dab3140852dea092e2d25580752f2de50ca12cc05311e5088575c1fca79cf11e9183bb2630a50420ca0a46518ce8508bc8b325c0fea794641ad253a9606a4c48856ac1dc5b10e2cc9189185b16615c8f25c2856952c2d250491ac64d49c98e2bcbf)
)
)
)
)
)
(k 9 21 0x14b0a0ac621e9fada2825849f94b2a40293e2214a985a450b5ea0a7a53d2f16d27eb09232dc4fcb780fe24c4ba1a23c14a21c31284c1146b48b48609d5132508d152c1b131a9794f25c12e3252f5bc2654b05fd754f44bd9d5a541246a183fa50b125b4329434e434a2dd39574050a7ec489e95227e9c9235745b55916753c25c4c8853621d51d528435e23ca16250f2a42ac1ec975a54b06e5d562427e23c8705a5b34fcb737e1bcd796715e91a869282c65d4bc9e134ac49420f09665ac6340be8798d18ebf8b3adea98bfac6508bc98561cd2a720acace61cb594f2852508f3c23021956f15ea18bf95321ec88b79252babe8b78990beace87832b621562c6097285d51a216c69d6719b53d0f49431250a86a58b59929a836caea962ba09791a5d8cf52c2fed4ac6087a1a4ca7ebd89196129e1822fc4da1ab682ac1565f8a743c5a8d2a462ba43cdb4fca9843d5d4e4634bd96707b27e5bc5cd6119e8696333aa096e17906d23452cb496a5bd230b71725dd0d50c15614326c31e22c5b9a9122c58bb3448d18d2de214368ab6e472ca994b36ac8a46162344a180aede976a596a2c62cea598729e5f83049197633c2545aa262d6644db14b36a4e4ae98912e614a714b36a6244b94f2fd0f4d4d50b79672849e95d2fa2a62c54f2e616d504a594f584284b19a518919e5bcc2aa652cbe8624d795911e14b0ccc11b92bac2942033304b78ca9e8d799a505390146744c7a72ac97559cb194b0c7a965754f49464ca594118b48c4f44f58b11eb48034942c4925434a0ad2a786256945cb3a8608f2d264d4b2820d2a465a56f50c2d2504db2d633c4c95d53c48c4949c94163ca784899e5c858d410bb96958c8ba962d65e4ae89753cbf354d3)
)
)
)
)
)
)
)
)
(br 185
(br 154
(br 156
(k 9 17 0x18e5dc3ac998c7142ac86095b18e33c56421c6788598e508c53162a6a1ade1935644a8bf5dc56ca990a32661ca33c41d6d396b1533261b654cbcb4eb78b795363c69cc7b0e2a63266ad595dcd3051813a3ac371a6ce9a51daac9535dcbea9605bc02759833221cd33cc58508b336c6885e4c134277867c9339675832a1a18a0f45a9daba8384b6b1e65cbb8bb8d31d636cb30cb8a998eb78a31de3845dc709a6508644ce9a53c4778e11f467469ccb9773ad0d5640b55d4ed30a3f470810e19f1dabb99e31c619e23859d564beace0ef10d1821a672cb73ad750cf0ef5dc354709cd48c3bc539d6acabe1de1b63bca12ea1a15d4c69c1306788f8859b9a1cd3e2d09d91aa7896d19d5d4254b5b4aac97d5740cb8a7674c8985564b397d3c46a869cbb8d11c2a99d62a6778274beb4e6da9687871414678b3a784c0991034c679e2ceba219e48cb38728ef5fc48d4330c0ed59d0f0ab1e2698699a21a6728e11debb843c34c5f9dece8c89b91a2b691aac8a18564d32de43cef1a23b46a9230b196734d7757c23414634d9d3c4685753c25b4675a557412e3847895e1665f8c10c4ace2fcdb0db58c2c66dade17b34cd980a343d9d30aac97d2c678858cf136c2ea58cf116a7699e0ab2eac98bba863b4ef52d17)
(br 161
(k 7 14 0xed2b23c4c104babebb99305d4589591595dd5f34d630598f11b657a9642c27a564b6aee0c89b63ad592ea788688728e15dc988d48fb16e75abe0b33c5670af9e259d6f0759629182b2bb93130c3c4d10988c159cac9b63854b3fc564698c90df8b757ceb0df96d24a2dc72cdf992758c0b5eb79932ee18f5dc529752fea59de075b021bf3bc7fadeaf8d086ac5d5a13ad8154d47)
(k 9 23 0xa135e778f154caf89b9131b62b277aba4cc067aee2fc6199b0e7993336918c35bcc7ab20c934abb8c333e5bc9eac633663d5b0ac8518ac8c164d7733d4b15d39e63d533ac2de63caeab256c28d4b2a6708ae95f31252c2a55306195315a42c598ac8baaa652c54cac8811861e88d684cf0cf64c15a314518b333c85aee15d7352339418636d592be16b0fe5bccf30aa98c134c68868464c69563564cf9915dcc18c324636c10673cc98c1146bb8bbb1230c6da9609314652c33e498db85d72d370db192735875d472d6f0cf1925d55d54ceb07598654c574618a51b6a59c2878e59bf0ae30c574e51a22ba708b18bf9d530a7243acafadeac95b07db4234e64c5191a384c0aba9e9fe14b5dcbd98718e33c0d9aa662cbb99333c5f9812dea58c7266758ff51c3264f419e468c913d2fd5d0c3162baab25b40fa34cb7a7aaf8c29a109b9d33ac60b921871d643da12ee6a55d159312644bcadea99472660c79c514a5d487ab24f4be838577574a30baab206948967d775757f067aee51d9352cef494624a395f2d65b4ae85747896f33c0519855d4532de304cf54c07a45cbbb3a2ea6097152d0f246296564ad824444aea11aae9791752a6b599e89833c6996f2da162ae89543d0b010a5bc872ccf116e2b257443c5f97f3c54b18e2de4cd4736c0c78b33c585112395750b133c3c5771530d0867a62ba9773c42ccdb52c52cba93119ea39f61f645ce13540eb22eb7aea5c43ed672b606d95b2fcb799345c7d8c18e11670be8c969cae96f25cc19b629d0f00f636d9173c67d935e45dc648db186ae9dea583bc16e35e1f6858c0af22cc302508b33258536c302634cf9b63b5a11aa39418e2dcdb48d0f5d436c2ea73ca33bcbfa960684c0a1e6d8ed26e384a11753255d54cfd)
)
)
(br 174
(br 146
(br 165
(k 6 10 0x878a733e2fcc396717f0b943c2b2bf9cf3bc3661cad398a3dc214e98a31ee7799e1c21c27791b2ad770e11ee13f2c4c38d536c0db11a3f4b934687986c18e98bfa6e1855dcc197f43d53)
(k 9 23 0x1a66782ece19c225c3850f3fc6b4bb8c70af1fe15ec98c319e33a5b9a714233e33ebf99b6ccc5033abf9a52fc518c748c18a508571925b8ff38418666cff2eecb8d33ac3ac8796f05b9d643cb797e0a12fa618b15d4ef010a3b96b156468d5384779ee2f260cbb8d50918ef33c1de33cbf0ab1d643cf75dc3ed9f2be3da1c2c097160c68467d7f30e10f3bc7e99a12366cbb85fad67b8b89a160da5033cbf1eed696b0e51c2b385f8ef57de12343462be2dcc98f6ad6d08e2af27084496b1ee67860ccd9812f22e47b1626d8918b711a5dceb28465cb6848d373426940f72fd233423fd772d6cf8714cd9b60592f27b9aac19675a428cc28c7033e5db5270ccd17e2acef0559872fcfb0ef34467833d2316e1c33fc919c52fec19d61c248c5c8f59b3214db3253f0fd19f26eb587f8eb0ff65d8356c3bc3bc3ac568b1384b69fe36c13f324e11ca34c216b487f8c7385370609693247d9de1b6384639eeb585bceb2161522dc5f9ca0ad234e10c09d63853f1691f677b060d28ae5b96d0eb1864fc17e3acff14242c63a6e0ff1663ada10eb564c938419e2d6709f6778e50709d642c878e556d770bd9590d33ecef0b5a7e7088797b3955f4f434234ceb1ca1c3684c29753bcb086997f2be30c6792317719e142c29693bc3bc1a68799f1deac97f2ea75a6ea9830ceb1ee3bc6d9009755e43e843c7b81de2cc35ab23ddcd04287b8d6acb4a60c2ee7590b2be9e96162c3e84dd5930662967684b6860c7b9e1694a99ed5e41de59c7bb4267cc1834c7096f3ac728ef5659d16b19d2be1eed2b3e54da9234804f0842cdb1a633c34a9b86789b97ebb96f27e75834cdb17e564ba9de33660cbb9eed08b38708b3bc2d0834da12ea785a51b31eee2af2508bb9855f539)
)
(br 106
(k 8 18 0xd31b633d5b16f2ee5d4b69853dc1a6c2ace0db2365fcb88f72b25dd0f2ce2fe67a960c51ee5dc67a968b95f1d50b7a1e34c7b9e219e3dcdd0d9a1e45d4b54c36cbb8cf2a69887e8b196e1a617f2de598adac67e8f136c0af1a63f56b2ce5bdd10bdba27549d0bf9672fcb7ac67b87882f6e896d6745ad713dc5999e0708d65b89c9b6afa822f615e57c5b8679532d68b9a616e2b238459cdd34d0f0878cf54c6ea162d23f40855acbf97e33a33ad09b32d669d4148c6986999e52ca99ee9b86383f4db18e37478a1e38459cd18214d5ace5bc4597e09336d0f16f1ba679f617960cb896305c946bb82dc4697e0875acbb9411f45acbb9f658d6d17f65c5bc2e4b09d70d22ac2ad6b2fe5f85e52315643ca096e2825a4db3f43ecbb8c1af21ba428c2a825bce13dd3f)
(br 126
(k 8 19 0x1750e11d648cf719a2a62fa65c5f98710f59cb89532fe6d8d31d60a9a2e1a964d7774cbd9de0a33bc7090f1d69b845cbbb262fc2a66dafe7ba961d630a314db30610f1a64dcbc8cf98a50aa65f53926201ecbb87b8eb18ec294217e469c23b47792a0cb8f7694169694d48afaf22cc952859b0b5ad2589b616b7d42e9920fb2e25a4142639972cecd8b496f272589b65dcc50ef17e36c0fb48d772d6b488d3953f0649d62967793f22e11b1f69f816e919674fdb52be272779b61c22725fceb1f616936c69a2e16718a858a317e062b6a919d69b82d94b1623ecef3947b8584da99d31675869858c9536cf7058cb7a466da2e1b630cef5d541)
(br 96
(k 7 14 0xaf8fb1fe3dc778d30ff1de2448507b93f37477a7227252c5dd3d2a63bd1b15f1ee34c77834d772a63bd1b0d31de9c82d63fd375643acb58858fb3bc8b8f74f416927a3dc8d3753f296d292a17712a9f9532961f61d64497b13f1f63ac8b4f452cbc977585b50ad9de3dccd13f26e42a674d4aee54c619da2ce3bc5988514230261ccf8f7077a153c457cd7b4a9c85fc77aa6695614f575)
(br 141
(k 8 17 0xf66d8c92ee59c22e628678d35dd4b2ea06798a789752fa9c843cbba964c5530678a130a6d8272ea8c721c648ce89561433cb7aea77a8205fb065dd692be19e468ab1673ec3bc5f8cf3c422e59d7d2b219e3bc699a95dd4b1771664c5530ef2f657c9f8699d631d3905f8c72d24c45996319e6d8eb1f62ea52c1b560cd49ad2ea6290e77a82728674b09391532724fcf11395f45d54139456c950852c22e2714b0a96564bab4a66836c5f8c72ce1393ac7d8bf19e468604eb0ff59c43aee9f830e45d83234b88314cf1a6bba9614b36a3950f54c2726d8cf1ca614a58fb06147298e5a4db2968ba826e831d3f22e59c684d39392b66757706993943cb78ef54c3bd4117b1c20e12fd9b1d90b5bceb49621e2bb953282728bb8b49c25045a4a09de5ec45cc59771771de215591324e418b375771b634c77ac2d292a167684b086997f2dea99415d53d)
(k 9 19 0x16b1de45cb78bb9ca5d42d233cbd9ca2de778f75045dc729671165d430eb38eb0eb314898ef2eaa0a6e26e45c684f754c17e3bc918374c58eb2d22b9eebb88d1673145ac7f9ca9f85ac3ac4fcc39cd36c34ce162c235af3b29e87787b8bb8e15acdd58444da9062dcd34c42864d3721ece8ef564bc82ccdd1b62b2114d31863bced0d292a5047797d0f13b267c429630ca5853d5d436c5c97d0ba9dea082ce8799e2b4f104dd972be36662ce2b3ad0860cb3917392d0b825847156d09f99f226759171e238a70b525f448c6d9371614fda50c98c5993694eb19e45cbeab26e98a06d8cf3ac2fcac9c1384a10d319e7884485dcf72b4429d90b38d790f33ed0b6610f27a2dda1694bd92a0709d95fceb1b610a26e69a1e33c6acbb9eeac85b90f1b615b12ebb824651a6ecd9d64fc6a4f7724dd1dec28e197b0358674835d45990e352674b117f2a6898578504e12f6918a099e54ca30dd27a5b9d62d619e57ca99d65ecd317d13d31c264a097d67d0b067ac61e20c2a823749913a1d4c510b1f4bc98e0ce8ab64c5b9a642c91af60e136c5f8bd9673be5dcd328d1719d0a097d1e22fd751a92c4234beab2628564f12fa234a08fa5e4ef15f27a11a374eb15f36d3f39539)
)
)
)
)
)
(br 146
(br 119
(k 9 19 0x19d06251b25e2aca11972ee33c639f61b6624b5a1e25e5acc95b4326615331832beb78c28698e11d52de67ccf2eec789b830ad294219e62986142589d15d40e7a6e678db3ac74d850eb18abb97e9c92f5645dcd78ce8a55640eb15da531e39416eb797757c9796b3ec5ad3f4f40c71929f89e939302bbabe2de69a860235333040bf31663da55bc2dc3daf603247b6956f5d4eb069b4a31c588c319a67ab20894cc6381ed755646782fce5ade75ada5dc9f89fad6a3834c338a52ea33d470c94fc187306a39d6304c98f705f9751ee75a6646cbb92f0c49b630413a6d8eb1ca31d9119e01eda52da21429dad2fce10bf0c66791a1d633c6d92f3253f3ec1829981c222465694d68c891a0ad12ad69fd2de64a7e0f72da99ab24e58b064825e649c23dd3f6b4ba8c59752f6605592fa4e5795841fe2da978db3ecd799b2d65e43261862ed6b1fece8d19a55dc9783fc7325e62ab21920d299e395773122de4bd593ed3d286b486cd370db1b333ccfb1e316d08d29bf1865fc9b92f192c181763ac2fcc7946ce8f733c7e8ab1893ae61aee1b36044bc519b332e1ed9d30a30663d750bd98611a648518891d670bae0c33069b9971af51da30758c351cd99a6ac82b430ca517ebb8db0fb1b66bd8f4f44dc878ab037156bba720bda8ebf91b286b78d68189604691826cc28d2f51c4b83046da5e64cf70db25ec39f614725e5d5cd1920d298f644f4a8e3ddad1935f58b0a38f76b4ba8c99391ee4bd7d2d2bcac2a58e48e68c95d4316c8937236b083ed9161cb79710624c5942314a1aea3f53903acfb192645752b20c15d5434f43ec6285bcd39476845bc32b0abaada0c90fd3229b94b5d45dd6d5a553)
(br 117
(k 9 24 0x2c6bb9a733c6d9830b332e5b4ff15b05b9feb788799d5fc58d770b799b3fcbb8db3dc123126d2969234bb8c71920b787ad280951b76752331eb7b4a6048d07f92324486ad234a508c931456c3d8b715b442bb8c31cf186b79c234c34abb8c305fc5bb5a428c30855dd636cd375640c51c27f8961fe4999b0f630d330428695bcbb8bb98f19d1ca3446957d14217e294e11a60c548cb718b0a3384699863166ccd2aeeaca6e1852ee63c34c5b59b2eeac99e30c918db43d390bf9b63067f8648b321a3ec6b43565bdad48c3ec28c918c92e22d5ad33cbf19172433d9f18907e9ad1a52316a3fc5b9ee2e2624649b60c5aee5b8cf1b69eac29f85789e8e102d258dcb12cc1aee6484357748cff30e31eb787b8db4fd430aca7206b1ec930be99d27a5844e4c5136c48565cb65ca305196924cd996f34c2fcc381ec9743c5a4699613dcdb09e96317f32e33cd2ab25a45650f5dc5a5831a75bcc352c2fcbf96d1a919112a624d4b5a18ab683ec60b4a5b4c5a7a60c60ccd9ee18f186d68674c539e34c0c948c25b5a5bb4a385595bc1c2ac8db0ce8d331e3855931271cd4ade6059313331234abbb0e1b61ec0c919e3db4a73c564d3286b793d0ac8bf324918cf5b417d314548d31fa50d6f30cc4aea11a1c92fc7b0bf30d7b0b7a460e11467db2235a7b8db1912da6b5c927a05a9773363853d1b62fec8b4a27ab79929f83f5a53665ec2f66ccbf1590f66cccf1c2468678348db6b4beb121592fe1a5564a32fc6bcac9cf2fe28ccf30c2fe708d297e3dc67aee0c319ebf8565a52fe5ec7b18b6256f06b58162470a7aa585641b630d7f1465f8d99772b267a965b55b51c0e517f30e6db122d2698e12da8781b363d892feba85d5891a6a589b9775a4cb96d33c6386156d296b78c49792b265c4f4725595bcc393751d53)
(br 123
(k 8 18 0x1670ca2d4be93d5849c84e4a3a461a533a9193d28ebb8b156433a33a9617748c4e55916f51ca584b825d4b26e5ac0e96f4bc7dca19a948cbb0919b535a9f89197b2c6a1891a8e5b9aa14b26ca185a4fb21e14727e268a72d4b73042469f8b727207aa384fcfb50c0b51622fc508ee6ac51a4606e879c2638b085e4ab13f2b2294449764289196e2865a49f8c717e15948c5f94b2ac4e44a94317752cbb354cd16d1c250c1c2ac96148c7f8355232dc2ce434a32fc0d69192f15a2dcb33446941e85a4c49369f937123146a394b33c272326a599e2ac3125b56f30e5ec99a8e16e7094334c3542e4384448fd644605693ec6249f83847eb4eb393d09f87ab09830b19933f469ad23540dcbae624fd5a52f52c4bcb18c797f1c26946aa7252d59021460ab24fcb19f61aa918d350c0b9322b0a7e2663f54b16d48c33cd351cdb)
(k 9 21 0x2be314bf15b09997f5653705bd8b33a5d4b3abe46d3d023462a6eb0a7e2b22b69fad250c919fe2961721cca9923314bd8b715316e58cad95f02967415f5f4a92d2b385b9669e82cc9e99e31c6d9532be5ed5943c1690ca2d463a1e4e4bd96317b57d3d04f57530e5bc6da1ea994342c26ca990b1fe57c2eab493d50ca38af8aca864cca994731c9f8b0852ca98b1234b32464fc296cead262812eb1a8658450d5f2662be978638c496918ab08b385794e31d5f4fc15eb49af18269c624c193d2b22a50f30e59c2c2c7a7ea58a595f16e31d530c48c717ed08b093317e31d3f296a39b614731c5790f05794e2a4a3a5e2be859533240c75b4695614fcac9530c552ca399e7d80e6324bf2d252c18e65d5b2a631e65c5f9a752d0f1392a6918a9a162d24fca59534bca39b6039a7eaf9530b38a736c64a9651c0730bf1ecc49b69f8a3a9654d613ecfd0a995f2b64e499a1e08d1864f4a999e1934f45ad5316e85a6e6984fd690a7182328bb92316f4bc54ca5a1e46c296c49a528616e34cac90b286cead22f657c978d316e42d61272729aa3440c72fc5bac25b4294428538b30b32b256cbb18e2944699214646ca39332fc15f312d68b095b4f4bb17d51c22458cc09a516e59ab29b85d85196b18e57c5ba7e56ca1a467f8c3058cb79662953d26626622c2b252cbf5dcb792351c64c54c5796152d2f16115f25e302a38cfaee0c0abeb38c0aeed68bb96b25e266c38979c92bea39635b4bf30a2ee624b59760c958415e21ce199f5b4db3fc61ca592f1770c959dad5e40af2a4b7ac258ca58b689357c6d8ff1769ea7e7d8b19332ce56cb09372a6858316314db1f62fd3f0214d2aee65c6da964dd5943c4f428416d0f6ad96729654cac9425f442a1e6da72137272879470bf16e46cb334ce1)
)
)
)
(br 158
(br 114
(k 9 21 0x2822ee6cc3668b9372ee3ec77a82b49630ef4fc859530dd17e36c5bd1727e31c06533c6ea2618659ca9a1e4fc43c6188915a374fb06198956c5a8dd2c6584ff2a416654cafa1e2d47f97b0879b67d96e0b38a31162dcfb2c65f8bb18631c6d9172267082fa2e593167374b4ac62bc1662b463a1e58d5b0c5ac63ed5f42c2b2b48fb3bd2f02dd9d2623ecc702fce116e57c77a5e9f8d32eab58c98af897ac27f84e8ff3ac7785d8758ef0b61a4488b90579f63fc758ef1724e9461ba36c698b913a5b8b32162b56918f1b65dc14e3ac61946584569fe31e77a962c2634af95931e5d45dcc09752d218f2b26e9fe97ac62d657c2ce7d815a638b73fc759ba2d4a50fb63d3f50c15a5f4f10b70b52861866ea2e69864cb795f2968b9b61e20a32d6698e125e42c6db1619e2d47d44c9f86793f1b654c2d46e9892a65b9d61a52ea7886518f1e25d54317e77a721692fc0ff2dd2f37421e2445a9772dc7d85f917384788878fb3bc1672c5172de3bcd3564384698eb1663ec77a821753fcbf96f0ff22e564ef0dd4fd430698ef45c9f8ff0ce99e19d34c7794345c33d775a462436ce12865dc2fcd359d4b02624d8dd6245999e1fe5d97b0ff31c3fceb1c221e2acef10f34d5b059cbb8fb43d8932e38413669a2e50c52c878f11f677aa62f618f50c2b4e116e7f85a4b71c29794158d1b)
(br 194
(k 9 24 0x1ee5d431ec483846e9176247d9771a6b38ef0d79c103bb8e7047dada2eac4a1e59c708678e13bd530ef2d65dd410bb99e31c3fc9f9d62f6ce8e115334c77ab615334c708ef0b3b36b497b564b1a3615f43cc393f0fb09910a2fc4d95357c6ccbe96b42c8d8b183056327e5bd5f36cf110f2b24fca09631e27b8608e2af61a57b56d2be5049f83c44c8b690b2ccff56ca99ba2c62b2142374b715f59cc382ea5dabe59cc997b2c66049f89bab62c6ac99e2b25f8519591ba2b4c310d31d0f0a99591b631d0f2be8b826e2fc8519443c518bb2d4a085f9411e26d85bccf30c5ec878b50ca648dd44c7f9da2b236c9f95f3bc56caf8af9a52a6c4836ca32b25bcafb3a15e63415ef698d1eec087bade2a45d95a70a5e0a131667cbbada34c10f08a6d96f19e69aa658ca5856d6d0d99773dc8d9a626e34c97a167882ee5645ba6e52cb18c4aa65bccf1ba2b26d85bc67aa652cf727e75897812f7b4dd17e7b87b9a646c54ceb5641ee59d7725eb18758f752c9f84bca315aad9c23bd39)
(br 186
(k 9 17 0x30e52c5f8519fe43c64cb48a34bc51c7f8ec9310afa1e2bcc12d25ac0ba4c8a3182a1887a361829c9b60851b64d8a90b18c957cbea165ac21e6e4ec90a305391463fc1feb692f2f68d99e27250c8d9a67885a54729654ca085a5470b19a116eb68295696cccba826245a4a0a9630250cb6aa66d85ad5328250cd33dc57c348a39372be5b8c32a60d354cc1833e9ba1a6bd5f1b613754cb71533dd391fe2da60454c54d893dcaf85b9fea183ec64aa63fd1b3ac19e36c87a5e54ca08d28879a61d6bd83a8b51a6b696611b2d4608eb12f69434c7d4e696ab69420a9b5e694d316365cbd96d14725ec9b1625e3fd4312f28e17b4bccd8d356ca98b1abe28e4bd4318f2be54c4bc9c98128eadadaea82dc2cccf2d4304a10cf3250d3b446c2a67897d1925a4a095f297088a5b021935843fc67a362d25f4c9a5e7d85bca58d0992668b73aa1825042d9a519246c5b9d630612f3345b9b351ccf94b5a452d9350c3726cc5b97d3a2d28390b495f16950db32b6ea981674ef)
(br 90
(br 234
(k 8 17 0xbd8a316e3ad692c657da53b22d2ac96d0ba13f28250c54d813742be4fcb68a922e678c73b4699322d24fc5a4b18ed4bcc10ac9321743ac3ad6931a6082eb628d89795f27e1c94bca58979521246887d91230cff0c345c89816327e4d99233cb718227e564be9832a68d9d61373acd30dd08a286a08c10491822a52f2a67b81fe668bb15222e16662d2f694a31691d6154548dd12a1f6d296e70ac21662fc2286995f2fa059912304ed564a5a1e44c70862c56ca5a1ebb9831cf16e50d5f1773369f9d642d39)
(br 250
(k 8 19 0x1630f74fc5a450c5056315e1fe1f4a1a7e312312c596d11a15f2a4648bb0573fc7ba7e05798b6cceb5a44fd63695612dc0fb0b72ec549bab09695ac5bc2ec3ed3f2de7081fe5197e2ec2dcc90e130c638709a245c898cf58458c584e119a2c258da53dc3fc8b90f3b52f1692b62dca989f83745f96e7f8cf1a61b13fc8987b3b40b719ed2a7e5bceb5851b0afa1e44c8585185b53f2c650c469892dceb4e421e699170a733c858fb1ee34458c9f8be8d352c3dc2686190b0e43ac7d8251241a852c2492e29c5516b3125f4458ca25450b4a6e98215214b34a50c598c3374ff14b44c8588792f27e52cfb1920a190f15ced34c2dc50ca0ac65bca59533dc99)
(br 258
(k 7 22 0x8595f0d283eded36a5ed593024c8a9b6215346c57da56242dc98afe5ac13217451851986214ff216a18859826e8c919a12f2fc2dc859f6236788c128668828c8b8b18ecab2978c12a66e8b4ad67b8d30565a52da604990d2a5ed8857da5624608b79a65aca19da08914234c6496e27e608bb8429893fca993f46ceb0ec8450b329657c5f50d15f31d0f3b489856cac99e2dc5f4b6abe2da9f9d642d39)
(br 266
(k 8 17 0x16d5041824bd81565630c10604bb8b715c979ba4dd612c69f8386c497b58431260d8150d4b04516d43c1a62dcc4a1a89818e70d43189284dd192334ff0978952642155f1822365b82a561182b69873ec27e58cb71612eeb69ee1ee1471da744be9592c6b08b0aee2dec496e13f26e398853041a6618b70a114e67857ccf3129fa721773127f83fc67ac29fa367582deac9814bcb582da679328d8c09590cf2be6352f2b646cc116d2b29c9e20bf1ee58c1ec61cfb46c1527d96eb082dc619d642d39385a5)
(k 9 24 0x70a864bd8936222e1d60953acc926e5b84198119a5ed2f182b08192d6982ac87b8ff0cf1e2384858ff4bc608384618851da978bb96131e7fa86b190f070a5e5b416e6bc579c233c374fb1823b475ac20c79fe2dc979baa185b943402764c698f58d3f0fb1a62343fd4352c2cc50cac9fe5a4688d31f62965a4979e207f8d32dc3dac2708879533ac0dd3fc678eb1dab0a7e8d86e93722e3dc5a45a5770fa3127f875a1a3ec18b4fc869373ac8b9131ec1f66491a5b81365b8c33ac28c2d2c48450a330cdd19a344ff21634c8b82dca399205b9696248b8ae6e8d33dc2147b9e202b96e3fceb186334699173b543016e31d6f3fc8b9132162c2182b49ee2b66c4c4a1e61c1433fc7bab257d630fb059ac27f9632be56c87a7e6e8c911718242c2fcff1e2688cd16f1522dc564b695b43c9f91705093f374ff3b428eb487b8bb0f71ba3ecb70f6b09c297830478b262c2304f70c719e2dc608385611e27ba7eb5850c2845b8b325e6e9fe44c688bf17734c7d85b91718e34ce116d17b1feac9433c458cad8ac9772d26c4c495b3fc5dc5495b3069f9d68d8f882ee4c9ba11434cad94b2be2be86a1e769131c216d152678b73063967048684aa1eaf8b09894fceb2169cb4a28e3127f91715b0adb4ab488b8e79892867fac28d817e708c31a233ca302ece1152334648d10bb3dc679463b5614bc1d6b49532be08136a5287b18714e2fc4a9d603ec4b9022244a943694490891f6268a93742864343a2448c912224b4a76ac25b85d0a196b5a412f3b4759632eed28124784ec9126e85dcb73ac6988d6b56104bdad69454b0219e50c10262d690345b3316248390eb165a51526eb124285bcbd85b97b19b3ec698f7585a51a518ec48d28b72c615b6957b1612d669afa27e35ad297d6341a6d2b0236a7b4f12640d3604be95f43c708af8b09632b2234c19892dc619d642c5f4f14e625)
)
)
)
)
(br 82
(br 226
(k 7 17 0x7d8c32163dccd8ef5ec30ceb18e1de3442a4329c23ac50cdd67da50cf8cd4fcad94706cce3ab660ca1b4a51d2f0a31825ecc32160b74fca5b16b4827ef49a52be435612a6c683fa634dd4fca598b04291b694e08b0b16b48a16244e4a394b2b6be81472152f186b48bd91b3263265f4bd95f1c2978c35bc1ee66c2d186215392a6ac931)
(k 9 17 0x3e25ad8112f216764b58eb1373bc764dd5a4764c4a821d679c9b8e12c632229651cc4ad210a2244c961604b1897ab26e869d1b3364bc85963181564c9067c6e90a2b470ad258cc89895043364bc5a50b152384c91695046d7b45a4374b4868b121697a4758e11816245ca86b097d0858ef15a38561161264ce989504a9b1a1c910a768d111b2d2708ef3342b6564e11de0ff18e6e8ef1b6a181ed5b07f917384a18ef5851b15f0c49d95a43123458d17d154dd216b096e16e43c5790b1b902a33cef06d8bf3da8d9433ac668565613022f65a4bb98b302c49ba0cd5dc8592f3248516f2c652c8793f12f2d634434e6d8c719233cfb0db50cef019464ac2564b190f2966d9ee1f64dc36d0f1927584350f156312509da6082bec690f36c21e3dc7790b36cc90b598e43c66cc49ee508508ef18e7684fcd0ac25f411b2dd612fa7042c85f5610a1ac246d891842512f2c22cc76943214dd26417750cac98910a6e94b05099e30ceb1fd0a911750c599ba054374653b42b20dd3ad5f2dc1ee2b6308a9374a3385396942d24fcfb141042a1e5a4bdab254cf71630ceab2604c488569436d171fe768324564fb5a4ef0d289b2d22dca9b121da3ad7b0da89956443d5b28254cef46c28e54cdd19258cd28648c136a37500828ed298d7f4e0b1266d690c490a2b54111b0c15a425e3bd696755950c11b36c6ead22be6353f5ac2b256c32a1e26e52cb18beabe4fceb0a1ab252cf74e60516906254b30e1c2cfad20778eb324708da375812c6f68154dd1b35a4c086eac654d8d0ef3340ef2642853956c5f46094358c5bd5f139296028cfb634759b63b4708ca3923ec9c84da868441ee408aa6e84e86d8dd26460992b088d87594b2c6608c69d958569695f5)
)
(k 9 20 0xb591b06dbd27797b0ce94670ab625e50d630ef1d634c70858cb710a5ac2299f1321fe45c77a3602ed3f2dc8d9d627e6b4d397b3bc7b0ef3041d9334e11823b477a5e42cc90bb9a61fe1822dcc93ac334e123428c2dceb2c65dc52caf94717b4bc57c14e9f9465ec57ceb07ba7e5f96e1823a8758c31ee458305472d6c9b160d0b5a428758a59fe7696f15f70c3dc8b0ff17634d8f50cdd58418616635e50d8f3166e8bf26e1de0d65bcdf9baafac2c683ac7f8e10e12965ec70c6b4991c2c097719313f3ac3dd7b62cdd07f8ef6b4150644dd1a6a18ca4356111b10d604bbab637eafb120d35dc57c778758ef34c6da721b64bc77b2611725e9caf6070ac23ed771861771c22dcff38e44d2f0ff2269b8609d91a664d0f58c35a31cb702dceb3fc8b95b46c2dcad97b1c297adeac8ac85dcb726e2ee1a4609ee45c858e11deb08bb86e8c498234c788a331c16e51d89192304f721645c6ccb59892162c23ec573bd430609ba50ca383aa26c5b9bab09473dc85851cdb2163dcf1034ab63ecac9432c22c256d893bc36c778fb16e334e14bc36c50cb712f65c4bc5baee29650c648d345c18e28d610c22dce146d69)
)
)
)
)
)
(br 114
(k 8 16 0x25e9b96f54cb184dd0f18f64c6756752d690ad1d669419e57d2f28606999e48d174e4f1026b9a2b56112f28614316e4bdb506ab09392d428ca18c29931e28d92315319e77a822be63c52ca1b221ad51c8b96a17631e54cc1845c53a1e3bcb3b6631e4bd6352c5fc979932ce3bd430d31f659ca58ef51d690db1f626e75852d2f28e3bc2c4b51d95ed69054d373ac858fb48c4bcb350463c3eca38c318e9789784b9b687a627eaea0db3f49787586d9772ce52c7d848c48cc52ce6d8d345c246584eb4dc2ea5bca598a3ecef3f5410ad9cd3f40ef604fd25e5dd6151c4bcb596f2ce45c3ac3265dd1752cfd16b3bcafa72181674844c55657d)
(br 134
(br 186
(k 8 21 0xb4a8e58cad90f0b494725d4b2a62a62ac2a6584fd52c9994328e03298228d430c634c2cc328993f4c914b2b22fc54c17e448d352ca1ad214b1a64d98226e4e4cf354f7028d43324879fe25e1fea18b72a613117e9994b51c28e1ccc99592a652c4bc879762965fad22a616936c57a9616d2d26d8a31561bd473045a499897a8e599ee050c99942b492e2cc9198a17e5bc304ff21e1b351cb19ee564c7050cf721e2fc57a5e54cc91530932d25b8bf025cd55a44282dd2f21e518a595e28e4cca994b0ca5f4c136cd10f72f64c4cf15328643cd33ec16a19e2d4b751ca585194b0685532be4998f2fa58ca59594dc2b26796315b21eaf94b65c31e72d0f2be17c6d9592dc57c5b95b31c54cb196117e4dca59ee9c85bd2316a34d4302be16eb497e52d4736cfd3ac304a994b26e56436c639471fe9787fa862a630c2d46299e1826d85f85a99e16e54cdb15b31ceb4e4ed)
(br 190
(k 6 14 0xb7ada52c1913f4e4ac60b39932c65bcdb3f4c50fd2d4c2a8215aac96b07e8ff2ce3dc97a9616e314352d2a96a3ac20759fa43c6e9c53141913ad596147247b897ac2d28e2abe19345c7598550539)
(br 198
(k 8 17 0x18f3121d63f44fc5a9aaaf98507f9823542ee7f8f73ec69ad225e16945c668c396f3dc5bcd79694bda50125c73226e8ed1913ac1c2978c73ec3660be4a85fcb733cdd3dc0cd3dd8f0fb312b595f246384d54fc16e3dcff1aa45c9783d98925e0b561cfb0548cf374f70b72be48c709aa9fb8ab09310ed1ee3ac5847b90f4fcc2a724dc2647e84bc9f8cf24620cbb16964c4bc1ee9f92f584244449835a5d53544bc7e9693265287dabe615410f722e63c6d4cf1d63aa8786056b6145846a9854e45b4b49415bd53)
(k 9 19 0x4bcc497f51c7e897a864cc326604dd15f40276a7e1d65653909c89c952384dd13a28451ca993f2b221e1f631c678ed4fc3b49f8ff58d2f13f04ba2e51cb49b60ee9795950c45c329410a327e75a72ea82c67149ca2e43ca99472d26d9fa628019e5a9ba4fd412d297b1216a7e897982b196b12f286a9897ab2da8b099108d0eb16a7e8c105aad23ed2f5bc5a4f70fd33a56d7b30e3223fc668f707f9da38428e2fd610dd57cfb1ee9782d26ea5e804c11fa9f80f623462ac25b95b4cc3dc3fc97845d612c67b9ba0eb28ced1a60a116e6d8264429ba344769174bcc519aa189f94309795f43c69917226724b54e5a50b18bf246ea93934a5a48786392f21e7d8c393f0b975405ba7e4e5612b254dd563c504d093927eb189f9937144bc2665bc9f9f6b096b2c612f5a4b18b927ea193921e34da53dc5bc8793f19e31c4c8c89b72de16927e5bc9c8cf92f27e5bd431a6d289f941272c7ac21b51d5264d0a826944bd3f58c6d5592a67b9ba1ba54c8782146997e43cfb226709aa13f38438445c1b63ece1564bd8f72e2a595f0f72dea99312da0dd2967f8af9f63dd3f15b2be44c7ba82978d287f94156cac8878f754d6b03ad3707b97f17e59cdb1c23ad4b2c6296adad25b452cb68c91aa3dd3f3f44dcb79632961a66255316e29656cdb0a32c69f8114588d5564c4979097ab2b69a53dc12f5b4db1ee54cfd4e585)
)
)
)
(br 110
(k 7 11 0x5993912f50c63c97abe27e4e55b2a6059b82ac94727e13f3ac638d350da50a1ac254cacb6a2a6724a193905ec3b8cf4bd3f1ad2b26ad430e11c926454a72d281b6d9a1e3129f84bc85504a3853a8654dd531431262d5f26650585)
(br 106
(k 8 16 0x28e54ca18c10a42259110f11725e51c9518f2a651c87912ba9715a41c9644a99475b42da5394734a4fc51c9f96910a5f90f22426cc11945a4b88c78bf2be0c73ed3f1474cc64d3975419319a448b116f48cb4a2e57c7d891a8ebaa8216f51ca59530eaac6a09ad0a59532862a6cf92a22463d630c7a8ecead22465dc9f99d07d8b951cc5ad24e41acb4a8209f982224b7ac234c5ca8614148cd38b726662c5054358ca9ada7b8a98c98b7a46a09690d0a8228218f3dd3f5845056914157c43c7baa6b6b1a16710f2ceb4a962daaf93914b27219553054d4b5a4b69eec2818f6c54b5a41472a67b8a762c20c558d350c1769193f02d53f214488eaa825f9f622e4bcb35b4e1)
(br 126
(br 194
(k 8 18 0x312708eb0ad89533e878d30c1b42d28e296a18e34cc88508c33bc36d2f5b4be9674e430d332c657c988c49a11a125ed28b5069d6736c59cf71d63bd7d1670b785f89763d17052a2eb39832a66d85bc295893066d9533dc2f28b8529ee54cef0588ef3268b8c30ef54c7b9a62fe4dceb5a42ce63cc195336c7b8eb5d431e5fcb38eb1a67bae21692fab392f4c54b025e7bad25c4c396736cbb84bcdb3241d330e639b63ac9bab608d96b25e7d8775b45c97957d3f)
(k 9 22 0x1231714bcaf9b63ec8785ed413bc7582c669a829b8b087591725e3bd4b0ef6acc99232f6a3baa1da3bc7584dd41584e295f4e41d617e4bca558c3ac3268b96726eb0a9616152c3bcb3989604bda8eda88b8f7074d4b24662a8e4e5a507d9932960f71a63acc9ac61daa5a82da96a1532c624606a1f697a7e3929cb4a1d622eadb8a0a7124329c5097a8ed2ad27081a657c988c72fceb21e4bced057cb70b72fe174d3a8e5f87795b21e54c5a4b79a525ea383f82c4c716e9f91721e918a994718150c50d230ef2a651c4bc87a623ac9184b8853129fbaa2e8584adb4a54c989c923643c45d6369c18e858ef27e50cbe8ad8ef1d643c58cd5a7eea88793f2bed2a726d85191b0e49693bc6391721e2829c9b62d24ccbd90f22ecf9a662ada19358c17e274fe8a09533fab49c2b68956345042ecc9052d79284879862c62a62da5a5432827785394157cb38af1631de54cb714b2d22bc7795b2fc262a09692b654cc70d996350419f3fab3865316a0969644af8b0ab6169504326eb9696454334e8b82fc77a962da2fcd38c34cc324af16f31c8ba8e2c628ca186ac5798b17eb7a8e54d2303fa54d9116725ee9ad2a5a1e6d860cd081fc378295894bd635049996b2da1692462ccb196d5056114b2c62c4cd92f2d6a18a096951c21eb698b2c233e5b4c594b5a55336cf705bc578bf35e5996945c6946499317d326b08a393713754d692827790f0a1aa658426c878a998b366194ef5a4282b790f2ccf734c54c60830c64953584ef0ef18e4bd1b15328e3145f56136ca08a1a4643ced0eb9a736c5b81ccb09412d220cdb0a595b2d26d97e09315e6d8b695b336294b497e648d29930a0ac24c56f31d470db06dadea395b05a8ef31d432a6af8b7943060adaa984b9935a4b18b795352c28251c51ca9a86674db5fcf71410a0ac258c5055f2b654c24d4b325373ad75)
)
(k 9 17 0x8d92f28625e4fcc1059a1e34ca1a720eb4fc34d3912f50ca9b8a28e4fc54d8b15919a45c978d350db50979925049c8264429594e5008a095304bd8933a2cc48a8225e6490afa84bcc4a7e51ca994312f805317541e8c08b095b684acb4a6281de36d2f17eaf9532b25058507b52f32450c619d125e14346d532d415a31463c60b9a78834c268cf152e696a9c850c5ab9a3245e416a97860986e6b4a2c2d0ab214650c8991b0e699e2cd2f1dea084e561063d2f735591b35057d15915f1863bd4313351c978a1aa6246685415b457cc791723636657cbd9472869784bca1b6aa98668629cd15f39a50cdb0ac9532be8b9a632e29c9b8d318e759e21a62a44a96a3bd3919324656ca99475b416764d2f27235e52c63a363bd4175426e6844dc77ab69c94328e352644ec9c50ad2b2ea9b52daa988991b18b3bd4115b2463aca19862fa282ea8b5077bda2b4ce96d28eada5f12819ec996a5f433cd08eb0eb50cc50d0a863146bdcd236d28e68979925f4c98978b52fa0eb50c609d334ee6b4a16e13719e69cbd8ff3ac6999262ac20b322e36c75a862a6a3ada18a6bc778b6af62245a8b314326e75a82063a8e60a46d6836c77a5e34c2be978d318a9b9532da077abe8d94b2ce4dd4161575)
)
)
)
)
)
)
)
)
)
(br 199
(br 146
(br 119
(k 9 18 0x4e4b591b21e5fc5a49eb065ec12f65c539b61820baa0b2d2acb4678d3733c4bc6dac2a58584b492f0cf3dcbda6e1852845589bb4670c68d61316a598353c1c2758c11bd13e2fccf2eea387d8708d12ac5a45499e30e5d433d472be19c4e44e58716e5a4a5a1e6d85bc9b8a92d2648a71ca3442ea9b9691750baafe12ec98670c990e608c6a599e0b0a8ea590f16e25cdb3ac3ec36ccba962dca78a5887aea57cb0a728d82ac2f264418305aea678e1284b08584cf2354b0305751b6a5ad246c2dc6d8e143ca354c68ccf90f06dad22728791b5acc18b49395ec6acbd91b57c1b619a9ca1e064aea5acb6a1e57d1b2d2a98b4825e9bad27582d267a6e7b91b53ca392607d9c330e5b85a4c396e8793754c0ffaa66d9822fc75a720182e396eb6aa64d49cabe182193324c08cd18ab48b495f2e29b85a49ca6ec5a9e05e5932fe7b8a70c553cc39392a66d8c095313e1ed5f52c2966d811a3ecc9302ac94f0e152c6d9d66bc19d2fabc94f5659351d3309c96954c9e94b057cb4b0e508e095f29632eb48c525c69d8b53c5a4a59ee13927ac38f743c3ac1467593d52d4713711b3c614609f23c258a35a53752c67d6b1a70ba94670c146a59935a53754c2d22a66ed4b65c9b99f57c2be9c8122c594664d690d9993182b496152c2e26cc493154f0439752f25f56119154caf875adea399e13d26e69ccf09b99e1d14dcc3ad64f827c4d49bb4e53cc119730e6444cda725c69ccba363ad5308f14b0fe4f85646d97564ceb2a60533accf51cc934c564b593315952c3247d8a38a799227cd357d43)
(br 117
(br 180
(k 8 15 0x1c73246d9871ee64c68c6296f1a639667c33d89193322bb98525ea7862ac21591666cd2f31233d5b4dc3fc17e3dcff0f736d4f13756d330c59ee32467cc51fa34cb794f1972ea15b32e6254f24662831251a6e698f71826782fe7e8d33dc5f87ba1e6d82e86cc3da6ebd8fd18932e6da5ea586dd9118936c6952f13756c246644bf1b6a78584f732221e6d8c51cac096f0468c948c48cc53123f47287b92f36c0a36749198a67856c97b123258552d3f0624ba99e9b8b70b74bcb793329e5b553)
(k 9 20 0x18a2f65f97151cada363dcb185f99b5bc0d23044fa9e9c85981c273c385931929998b5dc978708192c5aee234b725e34c67ade5fd5909c8cf2deac94725ead8272bbab218ab097153c1462cd612b69f89caa69b85ece119e1923fc7b812ccda8e69ade16d382b798112e4dc7b8ff4cc2147b8a334633d3f26a3224bca3a8617e3fca193558c0549592deba99e61d4726ea99f60dc9910e492e67c5e5933242dc9a8d118a34d395d4c38bc9595bc0acb924b96f5d4c9adaa997125e077c4a92e67c725895d55330e5c4b797b4dc21aba96d58c0d31fe54d5930636d3925ead93f43c1ee2da5f828e604b7b5a27cbb97e3925e46798b182344f70c936d3f0f73fc73c2fc66cf74fd370bf16a72d395845d41a6ba8bbada878db28ea986446d853ada9fa9e50d230428a333c9785dda553c8682cd2f2a6133674c097d2dea39c228e66cb196f34c6b4be85f94f21e64af650c12316660cd99892fd471891661a4a79b654c61ca388713e0b32a69b9473844b85f9b69782e43ea464bc6d9ee1f66bc3ecd305fd23234c533d610708811925f5ad36a614f08678a397e3dcb78c99851771b654c97b7a708c532e50c51d7b12f7841422d470b5a43581565790d698b36654d472de4bc9b8a99372f650c1b351ccf2f6434c556487aea0bbb4a43cc4b263824fd631891894dcb79a60cf18ab090f48c29c3125d4ac94234cf717e4fc879b606db12ba9632c2312b7aa69c85d428d771892ee53d6317956cb799e2faa38bc8408834bc99125d0f19139ac4aea30ab196f17951d534d54b)
)
(br 123
(k 9 21 0xfb15929e27e5bd472960bbad25854b2dabd8bb9234d45bc9c90f2dc2ce2cd472da4f4b09392c605a9f6b0a7e53c87815e599631f6bba962c616a16a66c6aa96b096d01f67e8ca2d4beac2a3a467097e30417726e43ce10449362c2708a12ce9197e28e25e584a38fd52c585232cccd0a39610b50da4e448c9f9c25197e24626e48cb691a2da5645644bd61312a58a32d4b334452cb48a5ac62c24d52316e27e5649a94714f4e4a333c13e19ad0a8e2f2584a3a4653c29e59c5ad6f30e5ec99a6e21e9c9231a72ce19d1826156916a678ab52c4dc558b0a4621c5ed4b266a39aa69838469a1e1423f459c4b97558c31259c7d86f3f5611a3366784604970a112e16662c7d88f0de1664cc9708f1fc9b0b32bd895a4ac82d24792e69a9610f694b68e127221e59c7096352c69a7a09709709758d895a40a33ecc88ca07eb12a5ad22d2355235853f07eac256435e698fb4ccb68b0a7ea3823c3d84b9fab48b4ac25642c43c64bad21691aa4785352cd353cdb)
(k 9 21 0x5997e9f8194b49a66784d4b4aa61a654c34654cc53222244695f2b2a5869858ca9b164d8b517e33a538b34f403d5d4bcaa6604b195f0b352d35062ad256caf9794fccf032abe54cad96717e2cc644448971aa3144f4448d356c9785ba6619aa985889b3222254b5a417e2cd3d296ac9b687836d5f2a65ec54c6aa6a34d2313503354f2a619e5b9a69b816a0f4bc96933d5302cccf4f55b43c0ce93659c59a7a879b64bd0b01a64d54715643c9797e2d22e4b7354629230b48c526c5484096317532618234c5b8a94f4b4aa62a659d5925e32e3145495952d0f2860a3584a195f4fc4cc518b751cdb3ec57cb39591632be59d430a316e2cc1268793929e4fcaf8a7a4632656c2cd3f4dccf099937246a793f3147d94316927a2be564999433ec24c2155b1464ccaca1e6d9ca344ff017e50ada09761cb09632b665c25ca710f2dd3f2ce3264e4b4aa634e0652fa2b666cc49535a446d7559ccba1e29d4b28653c2fd470a5a1e42d2f36c1f69b8ba9352d24e49ba1e699fa15b2be9996f2c62de53d230166578548a728d612c652d3f2ce3fc4fc99833e9fac259cac946a3851c6294a2ccb73ec4cc3fc26628d472d69f9f68d8ad8fb43c56ca793342c23642cbf29615e2be51d3f0a19feb19333ec9181424fd5b16e54d6d2fa2b6a585f99716e52d5943cdb085a6e48c5b82a69b93956d0f34ce1)
)
)
)
(br 154
(br 161
(k 7 13 0x5d44f9d64cccd9924e4344649e237e384c99f60c1272cf94f2bea585785e54b48c52cb69591632b24b9e215a26cfd0a5a462cce11da1333c464837e2ed9f5dcafa96778b72168b84699b2be5d4918f10cd92316a234af9822b47d8b316e688af923384ff)
(br 126
(k 7 15 0x5e44798225c8716b45c29628c58cad94f2fc34e5f97226e52cb3324eb03f8bf29ea59632be51c2be5f9d60c114664d4b051a9657d752722beb89de0b3146ba84aace879da1de10e2fcbe8b50ad1de2cc5f8572c415a32972bc85f9371de1dea99475d4e50fb21e42c9c89185d8d35dcb1846aa653c3ec60a8e7b9713541ee6994f21e3ac14b45c4f8fb16e4dc87ace57cb5831a6d4c3aee6ccc59ee53c9b8eb54c2fc75a8e0bf3ad5b5e4e1)
(br 106
(k 8 16 0x17b52d752d619d5d49c86d4b3564b696b2c657c29c1eaa687816d304ad99ea9a162de2a6c38d317e51c4e4cf0cbab219e33ac9963067b7216ac88f159d750bf2666c53952c175272d8aa61391128995a12e2dca717e58c1750cf2b5531265d8bf0ad17e55a96878305531a62fc5c4d2859ca9b861cb1265d8bf15687aea5ed4b0cf15651d6f4dc15a58d751131160baace5bd6d30a5e4bb1b9122234d354d233dc6dc09754c2c4cf0fc16352d711ec51a1e34c5f94f17f266a38644788c8aeeba96326e53c1a64ba96099acebaa8e034d6752ca3829aa6ba8a994b2e2b199e11e33d233dc3dc9b9872f657ca7ad67d857c679631f60d999e3ec5a8b31e287aa61a544c52cfb51d751bd2f29c84dc5a99e03d175674cf43c2dc5f9f6ac9ca16a6449b95b29e2c65b57f1794e4e1)
(k 9 19 0x2a64f4cf04dd592a6698af2be2a6117284d330657d0f2667783bd532662fe2cd630f12c69e9ee53c4dc2de699532be878b79333bca79da1de3ac6cccf1a61660a13bc599a63fc758598a316f2d66fcf11d6678508eb3850f070aee304688eb1e205b5930fcbf9e2384ff66c16a4cce52f214c5e4ed1c2048cbfafb059e28785a8e144c166678999a62fa709ee0a31bf14e78a4622c498f71a23b4709fe33e6ecb787559d62cc18deb0237abf97b1770879cd33c7fafeba838478a2e43c758ff19ec2ab23622d414a709fe1ca3b4cf2263ac2ee708cf1d67bac6a58ac86783c4cf1c234d230c514e564609d6588779a11d6cdabe1823bc8b8e532259c858344f721660c33c60ace644bb87f8ef051a2e42cd319133c75ada564f11c20f71c23fd7d1133764ccbf9932f6ac82ce678e16156352c0a73ac8b9d12c4cdabea78634afb9a784c88734c28a30be788d302d43e8f118a67926758d115a19e296508650cf3c4ef1f70b333c758b19a23bc569eeba81d63dc568ed43c1dec29632de5d54b33c3bce1565530bca9657c8582ce5dab233c759791da216624e507596d2fce13fc1a6c899713361c2dab798757c4cd4b14b5e4ef56d39)
)
)
)
(br 134
(br 117
(k 8 15 0xf752ca385a99e34c0c55b42d46daea5bc54a8e18a2fcc2a9e3fc28c59a7e5b857d7d312604c88a99a50c49467f85495f1916945f99e3443045185f885182679a65a8d28db2542dc6d9bd0a795f1326790f38abe98a2b654cbc93714f26ebe844d5b5044dc8794b3fc282a796f2962b6878c49fe6db0a2be4dc14e3dcdb52c7343b416a314cf1b68792652c6cccfabe3dcb1aa6baa7209f94736a5b4bf12a708f716f141296998b7b062145d430aa79a651c6d5413dcdb3f45642b26e9751a236ca59fe51d43)
(br 118
(k 7 13 0x2cc448dd1829c8b72868b82dc609390a366c698608d31464cd8909714b1826ea5e8b8bf36c4bc314b6856da52ea9c96b1c25189c96f28257cb713d2725d4c10af8dd062adaad9594e4d343c2c66093f21e1a617527aa9826cd357caca1e9c99e1632965644094625e708bb0ba8b54e46097733cff)
(br 112
(k 8 16 0x14f29617c5994614b27a9b976979431332de18b087314214af4bc18d54d871535bc9996e0854bcff2ec12f52c628d509fa82234a390a5184fca32a4bf3ec0d54fcbf1fe919170bca9658c0bf52ca315e2d25b4fd09b96d27e504a59766a8af9592dcfb43c8983fc45c7f8bf58cb78af1f643c2b258c1ba53b3eeaa96978a09611410b258448afa214da8b4b0a5b4fd15918a48d4336c1fa0dd2bc5b93326e17ea596b354a1a2e1fa7d8355411531ba9b95943cd3)
(br 110
(k 8 21 0x3154b0af2ed2f054d872ec54c57ade4ccb71a60db4bc989632be5ac52cbdab25b452d3f43c17634cb0ab236ccf05d34a5bcbd9c51694fc1892c22a92e2bc1362a8a92942da2bc4c8a3152c290a2c26d49514b1325aa5e30a29651cb5304052c99392ea8d316d304850db154508a90624a98aa0f4db12f224756144aa721692e24e4c1159164328688d225e54ca3861c878822d42ec493044e413327ec688233643c853045d0ca29e54ca38b20a73044ccaf272348610898932dc755b41b62ec67ada19734a24c9710a5b91213616d32e4d9121d42c86161451c990448c16f4272a795328eea8755e51544fcc397b2c6155b508057f2d64e54f6948d1612960b70ce2fc6b12e449a66a9ee0584f74fc11a314558629b63dd6316ea795b0db2f6a5a5e1ee36cad94b30426c9f95904288d2965195912a5f85f9663122ccb519e15b2b2b695f36d390b68851826d8b350cff)
(k 9 26 0xfb09b12654cbb25c5a5770cd1769f829c378932ec12e5d8ab26c8914b1f61f64d95330428c28c971633eccf0d284cd4f0bf9ab346d2a8eb496f3ec25426621c9704987525d47244678498572261135b4c2a6644a8214138e3125391354d0f2dc7949f96f0bb3125bcc9ad219e6a4c983ed7f2d6a78a7a8ed28505692c6ea8a094f4e48d0bf33e2b416ebb8b194f2ee8b92e0b0b4254c891724ccba93713353cac854c4faea45d4b5a42ea54d370b8912a08a09726784cca5936609a62865fcb782625b541272ad8a599730e4c5692d62fe52d6313928269cb6aa6878296ba84b98a8783159c24c50c9757c50428c5d9892ac2acf09895a452d5f09b25c6491e2826144ccb695657c52c559672de57c4bad214a6494e0b6ab6a094314e59caf95e0d89852ea5a55343cb716926216658c69a962962bd612be5f85bc5a4ad8bf21eb1a821932d26149c97545d4b28654d2f0609a61692942c2698c91425a58552d4f1692dea3810abfa2e2fc0a736ecd8d55a4b88bfa82a582054b2ce754b1ac218a614b693115ead95f2a60851a6b186156134ea5a9e50c584b49752daa3a462b21fa2fc57a962dc5a43543f55319758d412624bc69c3f5672bea595927a87857a9e0fd17ea593351c51c8799e7d91314b29e15ea1850ca592e609fe2664e4142754c134c4cca39fa1855b454c5083d26643cb71a60a99668794b4e45a4c989126651cfd1d4614614678ca2ce4ccb794b504850d0971504648508c930429e54ca09612dc304d31752a651cfd0a99612dc69baab492a282284878be83ec50a824cc9c90f16f2e2304b4afad29c514b2a6c29fa12e4ccda8429333ec4cc5994230a5650f2dca50a093616e28c07a4893629c43cd1172b48122184b79f6b494b21e3d81335a54f2c6584695473ec2546998552c3450f304d53dcdb)
)
)
)
)
(br 126
(br 182
(br 106
(k 8 16 0xb796356c23658c895a51727e0b346cbf057ade58c5fa460bf2ee50caf94729e2c62cea395f29e2e56945cd315b0910872720d3126439632244fcc12cc328c396927e13a56d632fcdb43c48c54d0f1a6858b5043c458654fcb490a2dc598d312f1462dc698afa1e6d8bb3ec3ec36cc2ad22d45b813f26c913ec1622ec299713ed63504bc8b497559c978b39614e49985a49f8d35045f97904bc9726c5d8bf3ed4f0b3ade36648d3f0b117e2dcb38c109b334224615a45a4b38b72e5470d354cf7)
(k 9 23 0x2ea5a4c2a2e56c608644146a394329e3ec53cb793f18758c5987d94754cb74bc26c979de27e1de4fc2464cc9790aa398a28e4bd752fcc93ac584b498529e2722664fc06525ea99632845c8b35d425cb5324eb3dc50c2be56c184a35049ca1e2fca381a6a397e758584a9aea2fcef25e768302af8fb21e61ca12fa56ca78c90a7afa3ec87a662b657d3f0b1097852508a7976b48de94f2fa9c858d390bf21e29e8453334e2ce9cab62be56c57d39326236a389ca5e7584e46d28e918e49e10bf09743c6d0a34e53f0a9a1e3247d92327ede82c68793f34e2e9bd24698baa0c950ca78afa7e05504a0c4a1192b484c58121e50443c42ac61612f2db9934fdd57942b63bc99a9e29e48c53c7da7e50ca3b7a0b1a2e51d2334ed082ecde83128442ad2d285fcd394312353d6328e25e2dc9190f4fc99b6a17f326624ef1a13521236a4b490a43c43cb714f3dd3f0c9a9e43c7da5e4c42ce48d5b29e9c87d8af843ca119262a664c5536145a4629171d62461de69c91abe36eb4a8e1562fc3dd2f44a43c2dc8798ab187d9d516e3262dd415841126450f0b75041d4549c93262c63bc75967504f70d0a822dc9196951c97aa613134264cde9de45c91a86ba9b62d251c8d8a08bdad277897a161de1b6a996343c5f8778b492351ca194134c15634c3a8b9166a992f2c216948cbba8e7b88b9471de36ced0bb95b2cea093922e5a99a0f751c6984bcbf3ec8787595b19aaf834cbeb4a4fdbd38a0cd38a1d4a10d320458ad207d90ab481912d2b095f10f58cfb2153f1a62b643c5097d29e9c953614e1)
)
(br 194
(k 9 25 0x6d8bb30e384f72363ac3dc8d8eb1c26486a96ac9861cdb1813ac30e759172165fac619b48c46cbf1920d22fcd30d69b63ac7d85f4db62464cb39aa27cf71171172f227cd319277865d2f11b2fe14225459a2e18a2cc2cce559c62473c5093a64ca71931423254f05886945cbf0519631892cd171b365d2f0a108f64c64d0f0b0a2e5fbde6d82464b989354294569921aa19325452b126d9ee0c16acb78bf1ee6ecd3045def2be6ecd325e60c648e53bc29c14f2f23bc64b6e6d8d32467b9d6b4a960ef64436c758708f73245a836c458d50c49b63850f2de7b8624db0db3dc72acea5ad2a98a98cf8bf34c8b8c98c93bc324699230778e14bc58aa67586a86986d1aa356c5aa67b8758e517e3bc302708d53163bcb3aa65dc17e69a2ea5816e34cc49c2314728ef54c34d5b43c34cb0ade9b9330758cd98936c6a9ee0eb58c5ac8591636cbf16e1b7087b6ec48878b746cdb0bf25e1665b9d629e7b843ccf91b36c3dcad9833ad4b14b30657d6f5a43247dc60c91b3eb4af29f87c5932c211726e4583bd1726ec9858df1342b38a98cd8c8b1246c7b95336c67436d0f26e7284dd531ca6ecef0f726e75ad2a5854c3245f8c51ca75a96979335d436c6a836cf71aa01a9ee844db1a63ac77ad2a5821e214b794b36c62ad2246194b4b2216e5a8859693240b31f68d992758ed4fc99ae218a1a736c758d09c2ad94f10f2d47f4ee86d8d50cf9b6394d6ace2cd910d32d561045c7ba96b18312c88e51c2a58a59eeb38698f71d619b1723d8f71a627d4b5857d4e40729d72c4b7859b1266d671232becb92f14e3bc0ef52c5fad248d4f029d4b2deb4a7e54cdb0a596b2ceb49752de58ca986da7e42c169322244db52d0f35531)
(br 198
(k 6 16 0x2e8cd29429e729a55a46d5712de4ccbc9670db4c49b8b4937584af9390b495f35a11758ca995f1deb0a822c29b8cb8fb1d6988bb8b0a2e2d497a86ba93f)
(br 186
(k 9 21 0x758d33246b4e696a46c48c1935f43d9b631658cd09aa7b95f05a9aa3b43d8e545c27cc59dea58758d32969b83227b9a152c9baa63223248584497b3225dcef16aa18264fb12221e4dd2325e2ce0bf59c62a468b86991725e8585b9170ce8a52c2448b3b7ac9831667d0f2deb39611b358c28c4b9ab2de26cb091e146538af1632de584bf167296a3a466d850967065d6328458ca716326d2314b3123266cc2a997312b19bd153684b309717616125c578cd2fc59c7d94e066b425f89b16f3ed23354f70518b718b36c1b6e699336ab18c596317e65d4b2be879da16f34c668e684a9a631472aa651ca5864ad677814334c5490e36cef0d31b65fc599ee2de17e36cef1ee4dd610cf8bf32467cdb26eaf8324628bf2dca590185f99234cf72beb19d6a0834c5d95f3ac778cd0bb1633166246f4c8a366d86245f9cb36cfb11711736e2fcdb2be6993705d8a315f34d1702244092e6da1e728d989baa660c518d99535dc729de1632ee54cf726e57ceb52c35442270cc99831ca7584383ac6a9eec5aa6a59672c6978918698db1de3ad8b0d31d63dc5bac674caf9372a63ca39452d7d3fa694e98fe8c53a6d69a158474cb09a167541064cf717e0628a11d4972c2204ce99275859d1718a3ec779ca0a716e7d8d799d0d364c734ceb4a2cea59ee6a8bc96733a694db06984497e6a8c91b73266d8c20bc9a6478592a648cb38ef0bca2e6d99aa3ad210f32e29cdb0598bf32265c4d9a725e29cdb52c19f2c6508c536d5f0fb50c57d4706759736e52d5f28651cd39de091a8e2822fc91abe58cdb3ad31)
(k 9 19 0x352a09610db33a0ed1956115f2dee4bca075c027243509456cb796935213e3b5610db2c25a4b7805674cd0db0624db19a3bd4b2c6b0848c768ef584bb9672661233266d9e11dab18e1505b51691460f62cca397e57c1d44c96e068d4f504b48758fb0b79d691a8e4e4bf053c9c897504a38fb4bcb719324658c15b52d4f246a091b2665bc53cb19234e51709196f504b495f15f4e50f36c24c52ca091b2f257cb0829e51ca328425cb15a4b78afa726d9de0648369422643497e57c9b8a73ac2c29195b45c28c9c89943c5049c9de76856d0f0bf2b65a4478ada1e6d8504b492e4e4ef036cbf51c9c96f2ee57c2fd372462bceb34cc50778878ef312694f29a931443cb352c4dc77a661561a68794f0bf0da294918d33168bac61a91232c6f2ab6b782a56317f1a63ed4b1bd246b7ace052c979b6408b916711712f112539b62fde519422e698ef2b410f1d436962629a51672ee0811121b6011627854b2be3822c55b675690c9b3e18b2c54b2b629664d4f0b22e5791471de1de64c1b65e55b45d4b01945690228e448b9795690c514634d6358416f2be918519935dc85a2e4bc58caf9d62c23acef4e4e50c490b25ee69312721931d65bc34d5b2c6e083ac6989a754669ad5841667590f3b5a50653943dcb88eb2621d62bd616d4b5)
)
)
)
)
(br 106
(k 0 0 0x0)
(br 182
(br 110
(k 8 17 0x27e4f44fca79412ce2ee54ca093f2c69ea3627e27e58ce4b1228256456cb396f2c654ca090a1b654dc51536253d4bc694cf98d0b39872de28ccf90aad9634e4b081361dc5089930e9795f2dc4e4978a31664c4bf1a627259c9995343c8b850ca310f30e978a797e7f88d9390aa678a087b8bf4bc264a995f36a605890d304c8811dc2a4a73ec0d3124851022ecb30d350d6118219316658ccf22621e384d34e53d2d43fc69854cc18a30f642828ccf1d645c7f90f62450c56d416751b04c9870b790a0f45497e7590f09717e7fa5e17f4bca1ac20a91464ccdb12f3ac2011e2ea9a556d0f4e4c5)
(k 9 20 0x28257c4bc8da6225e2a68798228e46cb09912beb49b619321e6d9de1433bc21e6094336cc9051c4d9631fe78a365847b8ef15a6788d96f02cd532b256ca3a362b659cb19754e4f10af94722e779a62c250cc292f324272678b09de7b851ca18c12d2789a20f727e50cf10a19e23ec9f9462a65649f95b0c8b0a3bd1b272878978c11915845d5a53d22256936c1533c487a36302dc82b658cb313d26d1b624648b19c54bc4bc648a0b16b08879850af93943c64cc290f4bc77a822b2136878d328e2fc7f9e23040bb9633168795f46c9c8ea9dea089e82be9c9368791728e7899e2c2504a38a3a5e50cc95d4282564a9b1659ce13b48511705193f3ecaf89c8ef2368785d52f236b49b6087a5eba84f4a9a364e443caf8a093d614ef0a9a364e45696e53ca38a39432722dd1734c32211b5d432a7a4fc9ca1e29ebe89c90f48cdb3b41a69e86993d624429612727083dcafad23bcd11d417528e67a3613f146234859632be67a723dc649430fb1a61b4b498527270844c458548c134c5d4bb46c09921d0f0a399e898c12cc21e5b94e10e45c9b0ad89b43cb09132fc2a68785f8a11755e49899e7582cc573fca192f087a5e2cc8b84d9fe23c678a7324282714bf1a646c604c2ac24e4e13b4b502fcba9d6a097d0508a91d644c2147554f36d410b195f2b2ba9e204b977504ef0ada8287917054c4fb7a67a8e69834ac2a8270a361fe36ca08f11a63bd430694bab0a4c436cef5052f17d2825d4788878f10d353ca1878ab25d5bd4e4c516936a18b286b092f3b457c69a72272788f716911b27250cf10c09a150cb49de22e2dc778ff1b60919776e4b08879ad68489117139236878ff17e788979433aa48c678309826490a0a198250450b5a4e49788a3022821a678c222a846d0f22e161236448a0b7a678ff2d4ed5d4cd)
)
(br 158
(br 161
(k 7 14 0x37461ca758c584ba8db0dd1a2394b58ac9b69f9f69791b28e14146c304af8dd52d170b199315e5bcdd16f38458cc18af2d659c362c48b152c7895f13f236ac8c9939166ba9b67f83c4cd19252c7082b2789b634446852d7b324c1262182334a0852c4f96f2bc3f992528e53bc1ca235612825d4b595914b182af8a584386499f5d4c13bcd3)
(br 151
(k 8 15 0x2c216f564c28af2dc13f28c5797651c54953384728f11530a39533ec4fcba9524e5890a0ac62bc624cba1e45c43c6ea2621e7d96e2de14117e4e56315e8d8a0a263ece136c5a468cfb0644e51c24c5631f6a0858d0f27eada161b616f2c66e8ed1ca2ec2fc9b9c22163843c5a732e6dab62dc36e4fc9c9ba3942fcd19631ba4dce132eac9fe1c25d46d81466d96e3844987096a1695acbb8c91393858556413f28e70cb313f1b6d1b4a1c2da97558421e5a55928236a6497b1e22d2614e158c21cb09752c6a99ee08d872ad25ed6b5645a49c8bbaf6ad9471852363ec648f754cef)
(br 141
(k 9 20 0x36215934c59ad26d95b056cab066aeea99673b465ca99692ce34cac94b36c78a1e030ad27090f3ec2ee604ba9532dea58ada822965f4c09ba32e2b658ca92f62341311662ea76969505632a65b8d102857756c5b8bbaa66985dc98ab65a45b9533750f0a08ed152b18d30d354ca58625612b25bcb4a8e6d85485eca943cf105aa8e2ea51c5a9e27d99e051a8e708e50b31e22d44699e2b2878bb96e1b31465b9b69f8ad9592de16e28e564d994b035ad2ce85897759ce516f29626ca39da6982cc2cc690f65049895921c3942b8a312c385b30dd0925845295e6da2e05f94656c599ba0a3166679da344584db06694a3942b42e8670b31ba5197e2b26d9c20ed1caac8dd2dccb9fe1691f65d49897752c3c5590c1a2e5dc98ab62ee16150425cc9056cb59612d2504a59ca5d4d7aee26ccf1b6478ba8c93ecd30675935648b8366a0a2e43c6cd7756c931c71f66b4c69c52ea67c312394709392eacf98d5dcbf8bb9852b65bd0f54cef)
(k 9 18 0x1deb48f70ef24409f34ca99de58c9f9171ee4a87b89b9171593dd851de3a89f95f2de58de50ef1da528768f70f73c4b50fb33e56c98b8a19e4fccd9372a6da8af9672c6ba86990b0359a61a654cbb96f3ec54daf3bc5f42aca53b46e87696a26e5dc778f72d662c3ec708db17506112ebb82ceeab26e38d5b027ba8e1f63bcc3abe4222ee4dc57846a2e1475dc439ee714ba9a660d6f2a60bdaee59db51535d47fac61ca1da57ccf17e36c12e312735a3694b19ee9f96e17b2823fd7516907b21654cc136a778dd1c22fa0d3102678e15a42a47f89f8d3204b49ba7295ab08698778db6440d33bc8d1d335e5eccf9bab084dd592fe2c2b586eabec683dc7f9ba36c7099f1dec08a5b1209bbaa6785f8ef0db10b22e69b4a328698349891667f859a266e86bcef2261de6946eafa789ca15b4dc6d8f72b25f4b18b096352c58d5f0ff2be3dd0f29438457c284688e117e374599893fda52262fa85856cafb4a42c879a65a86986986d8bb3fc89a963dc30e644f721636d531532b6878699de2263dc59d0f1e211e7796356434a52d630b7b12b3afac2828d3f26e34c608a539a3166bce59ba06e9caafafa615c50d331243c1da878f126e18b36d0b0e50ca23cef54c6441a67296a5f5612c633e58d5f5d539)
)
)
)
(k 8 16 0x614a9818aa59372a6648cd1b63bd2f0ef2fe57c3acd997b2fe2dc8ba8e4cc2967792f28ea9a360bd9de27c758ff52c27d5f50c3ac9185b8bf1de698cd0685b132235abd8eb52c50c8ba464dc52d853242dc8d9171fe4bc34d432d4182a597725e4dd7d58443c26e3fc8dac25dd4b2662c2a38778b728ea19895c41a6324628b53125eccb836c69b121663ac4d97b18ab1862a9687816e75a1eaf83946990e52ca999f31619154cb5aee77a3621e2fc2c6284629893acdb0b72c65bcc919a3bd2f0b199236c52cef246a1a821ca29650cad069ab25ecb58e6ac613e6255f0cf1b634d531891a63fd433c403698aacb9a18aec99d13712f52cd6ac257d7d0a995f43c18a674789d643d2f0c58c554ca194b15333cb595f3bd4102dc91102698cf1171666086d2d539)
)
)
)
)
)
)
)
(br 213
(br 154
(br 161
(k 7 17 0x5b4cd88593922e3fd4f2ea0b38c3344ff22e3ad5907790b1eeb7aa60b113e69877827ab79de51cc909715e788b52727586fcef4c41794ccd32628b82d4c33367fabe1753dc698eb0efada5e475aa62ea1867fabe18e2554f48c56418e3fd5f07bb7e2c5593acfb07595f1c27f9172163dd63061a6225ca7815f5d4c09932ce3c4b19a6608c39668b84b89f48c7d85d5672c60e15fd233dc0c145cc33fd4b)
(br 156
(br 173
(k 6 14 0x728e11d62841861ac4a82c4509321666248f2c630cdb25cb39e219730e1ac6798621c688e148cff22617523c36c708bb99334d4b0951b61872de6d8c327434c5b3c4ef)
(k 9 22 0x10f0f11aa7b8c29af336698eb0b51e21e2ce98b0c98d3246deb220971e2234698d51da878b696a3263dc5b9d65ecb30bfb3a5b4354618db6447793a0c998337e878c99a68b9776ed6f06d98316a0609423c4c89b6384644cd9a6c28eb0c39c93dc89aee33d6d03bc759a236c36cd543c34a6db360db43ccd8cf34d5953c6e44cc744df8d53dc20cff078cc336c678ed1c21b66aa1eac819e36c6aa1eacb5e5dc1e21a764ccf96f15e44c7fab26d8c366c21eac9773365a81468b99b3eeac83855943cd30bcb362dc69b0eb38355b90cf1ee354bb8eb61563177086b0634c77b4a1b6b686091712e1426bc18a2851748c5b9b612321c6d99e19e3b4728e11a119e6d8b73fc43c7f9d6266266878d33bd5957cbe81d62f99753c1a6778db19e16e758b18eb3fd5f0609e2c38678759fe3dcd28789a558d232faae85a85f5e92ea788d502b247a2e21d6f2fe61c43c645790cd9e343d7d59c0ee8babe10f294608f153c1867898912e5788b8a7b12679b622e21c4d85c8cf1e24cc5a9ca13e30c429a21892ce30c588b199e789b6186768e13fc89864c998b514f28d1734c0d51753c5770e11a6cd8ff04b8d366c6a9b6b382357d3120d319ebeb6218936cbb88d1aa7eac61aa33c25c509b61762040b325d6f36c568d51c2878bba66ac9ee0618d35dcb7ab217f2ee618bb9a6af9dea580d896eb785babe2f257c59aee758d506516e2d4ed06156f25c5d4cf98559c316bb8fb8dcaeab399e30c759e214a16e759c2878918698db1d61aa3285bc59aea565236445bc59810e62d7514f5e50f0cfade919b6508bc91a1675d458c62cb39635d428cd32843446a9671a64a86796f2ccf13dc33c1a261d752b25dc70a1e2ee1825dd0f34c34e61cbb8655d55f0ba9af5dcc899729e1915d56f2be789de18b2ea30e7b8c599e7892357553)
)
(br 126
(k 9 21 0x4186d977216b892326e13778c8584c50f26ec486d8d51da3dd711a557d631770295911926d8d51de3ad711af1d6b195f4cc1de6d8f726e17930242cc49b612336ced1c25087b8e526248c7591a1d62166d9671ee64aba0870531464f9da3941365c4970ee060aea26c8f0b3a1e53ca334e57419b6157534e528aeb268b845d5f29e2beaea460618d559d0f192599b612e60caf977176384fb0e52de9b8698bb0b895d53cb38b314f050982348b362432648c1eafa30a48cae942589b60c136cbb923354f70d984b574af8624698b1262ae96f2be6d86455f13a6186d99215d30ce53bd4b15f2e20a795f36d872ee32416f29e57c30d7d17929e2ccb1aba508c936d1726ea586d9d6ad8bf9370c91da3947d8d559c1a616c9b8c93bd5b05b1863dc57ca591734cdd82ea769de3dd3704dc6534c469d61d67d8ee9b51b58441727595b6a46a48d3255d0759920c93bced1a51f6324db0db3557151c3dc99864c918e6aee87ac63bc2df0e83250f2963bdb161459c43c9b95f58d8d0166184ed16228cd318230c6a8c90438b335e68cbc98b28419121cb197919f734a116624812e3d942294599926da1e3ac2de59c3581a6b7a1ecf9423ac6a9ee51c67c0b650ba621e34d8b15f1fd604c5af24dc1471ecdb18e27c6999277aea1de17752c9b8c71ee48c5e4e12165087958124a5d4c957553)
(k 9 23 0x4389754cbf94b1532cc6286795f33e16333d4f13351ca58678c32ce4dcc494f43cfb1632966981672cd5329e8794736c0b352c4d94f36c2cca59a68b80a6304cf18e8787d8cf53d0b3c416ebb92307897754cbf825c5a97f4dc2d447a962a652d0f1f667818ccf2bc2ee7d96e06b10a274f136c2c6635593365dcb6a46688bf8b722e51c45ccf26c09b99f2dea99475d59115d1124695a1852ee33c6956353c9b94b0cf182ae82ee304c88ad43c698f154ca595d5d5893dc52cce88793719e08712e31d0f16e1b343ccf54cad829669b2222e5a8fb1e2a3aea39a2162cc7d9e219e46aba2ba2de5759d2b610f67456aeaac9ca3841a6468a11920bb8f71deb7a1e34c58c5bd830688b33dc5b8d30324c51a231d7733675a461ca08d1a2758fb1623046a8498a3162234ef5dccf03ad631ee5d4cf1a23bc709fe9bab24cc3bc7f80fe619ca324708c11a69e8db57c07293d23cae9fe9bab6185060adac997743c48c8684ab221d63dd6d0f71deb8ade2461ee6256d58c48c9b8f736a26e48da50f72843bcb6992aea9e1b916aba93d2f204b8bb33eba9792da2f26456f24630d0f037a62cc916aba85e4c9574c8a6e18ab799e2ba63857559306a79d635416631463a1e574bca162ba19f5d4ac979266879672be6d85b4ac96f30e4cd0f38434c0eb2dd6f030daf5bd771af18a62cbcb0e87864d0f1a69995d18b18a28428464aba5e4afa6e77aa607597b33ec59675740a999eae9d63542ee54ccf3bc3dc234eb3fd370ae9d654c708db324998618cf2b6af833e6785187b18e2dc7b99f19e75aba57cfb51c24633a679771a72ee57c679f6879370618db43ce114714f14a614be9792be6d85dca31a657ca999e0bfaee4387d8d351cc33bc179354598d348cb38ef0bcafe53c66d670a158c6a8879de624db28e574f752d25)
)
)
)
(br 146
(br 119
(br 105
(k 7 12 0x2de57d4b26e049ad24e4baa6e5bc4dd4b54c32623d6f2ea57ca994b51c54c5a4b693d32e8794b061d6919e8d867b4eaf8f70c9aba182a5953162a39b607590ea38a38c8a96678628cf0cf0cf28ed39a937a47849a86a999216f2ba43c9997b31c19e19e57c8723c5194319131673ca1b5e28628ceb51cc3)
(br 95
(k 7 15 0x3fc2967e9b63ac33c6d90b15f46c9304fca394b26ec198a16ed983ad3f296bc90626e51c0373fc8d17d1ec978a538425e9b94b33c53d0b28c0db2d258463a364dc6244696eaf9590315691627f8b48b736cafa9e52c06f5fcfb16e07b3eceb146565472169984f56f01f2dea58fd13228c5bca595f51cc3)
(k 9 19 0x169039ac2b262a636c63a66b4a9e5bcae8b48b08638c1ad22dcbb3346d92f4fc2d24fd5f0b48db2b23e8eb60cc99534f45a404299a978a7aa6b49760638b73356942c37eac86457554ceb50ca38af9475f40a99fa1fc9992e2be575871692b229e9988f25e7b94715333cdb1751a32a66786797751c51ca9b86518a98a31b63dcbb05d48728e518bb30c2945d8c33842d21874bc6786793351d530f62bcdb12f0cf2a6bb97664a9603d95364c54d2f32416f564c91c233a9e92f2dc024ca11ec468c164d5918b3dc9780d65e55d2725d5590a64bd5333c326648ff16e5780f65b8cf5dc5ec5b85bb76af852c608f624c18553ca5ad2978ff64ce1852d2f1fe2dc284911fac1833449aba1753adcf29657c2ea574299773ac9c94b33c3ac5294b385532ec584ae9592ea1592c2469693345a412f3ad592962344fd395dca38b483055d1855a58b53c38ab49ad2ba4e4baaa66783acaf38414b272bb96912f2d254d753866789f9c2509460a30912dd530a795f2ecc1af619254c5097b2be6385a4a993912e5d4b72be31d332de85a6e26e2dc9993f28616e66cbb95d51c50c9fa5e28651c5b90b01b2ee2868598e0c1a965bd7718e50ca385bd4715950ceb30ce50758a50f642caf14328e4bcb702288d216578bb3242ec758a330ce105a47ba5e57d4b1892be9f83d9af1862be9fa8e6d8498c70c99269f97f2de57c2ed4b28e1525bca5986679f616916d54cbd9832e2a78bb8baaa69b96f1751c236c3ac708cd18aa7a722ea9e854c54cc91465b8a99261932d262d4f36d591691534f4ac85b5692b23154f0db4e430654c7da7a384ac94f5dd5f0db30616d36c589a327a2665a583106afa7e0cb95f4cc5195336d4b0b7a7a54cb4847a960cd4f4c730d0f)
)
)
(br 117
(br 169
(k 6 16 0x50c6786ccb099e5dcb6867adea38c282d2ae96e3161462dcd31a2177574c533d590c8b425a57527a67d3717531206454337a64aeab496f4bc5d433628c628d33ae6cd7512a36caca724bc312baa7a2c67085b9775b50f)
(br 97
(k 6 10 0x2fc578a30628a11fd5bcbf48c34c28c4c97e7d828e4f4a33ec50d233fc0bf9f6438b78d32fc21d23146a399e0ac93d1c233cb49435bcfb4bc25ccb8c12c64bd0f)
(br 151
(k 7 15 0x64c64cdea9e177312b1a7e60c2dc3d9b3306a1824c5499238458c5dcc596f1a70e662b4a2d228d9702846297e3fc6387f8f728c5bac670ab22d2a7870a8e9b8ac8a328e60ca1850cbd96f19eacad27d86d89b9b31c25ed592e24fd0f)
(br 61
(k 8 21 0x2fcb793d2842c65bd3727e6482fe674b79c2acafa26e7d858c08d1fd6f17d5dc0955bcc50c52fc68b4a16e057b1635aeed9a6e1ad2ee70a9eac8584ae8709ee0fd2da5fb3ebb9914fc272aca8691831d37028ccf9695dcbf4fc2fd4f66c33a3860d65f96e1a27ba7e4cc9e9430ae96ea797d1f6c1811a6297b2fc7b94305746b44b9775b4b08bbaea2c25b53f48c5b57b2fc6386b49f9f6c88c89830548c717f79cbf126918a30c725d9b2fa2f65f4684b096f5d4a799127a565373241a1574be98a72a8e058c4998a2fc51aee9b85f99b4fc4dcb1a9e366a399e1920cda8e5f8c71ee183316b6ab227e31d4f2d258c9ca466d84dcc91ca48c12ea79b633d0f)
(k 9 16 0x5f85f89532468a463842146087f1c27f8284a918a2fccf0b490f27a7f8cf46c2bad993d0a127a5b815d2b69b97e43ce11690ca50cd13fc2d26454f03dd372c2699b31f6a399e0ae9c23dcfb21ec186993f29e43cdb0b08ae90a4f4ad97e28c1c23444c89b94728cbf48c34c5f9b629e4dd0f0e118a2cc384a31323042b653d0f28e6d9fe3126cc10a62a4628e3dc5a54f34ccf66c137625612b20db19e34c9baba1a65ed590678db574a790f624a10628fd1a63165fd892e2a39332724f451d612c6beb5a0ae95b091a724f4a12fce10ca5a46081fe4298a194d103594613928c4298a17e27eb18fb2dccf5dc6905189513218abbab21c29e8688a79a67b8564ae89951c9c94f0ac8bf97d2ee78c7f4dc4dc9f9ee06f57469a8e51860c265232661328da8e0869f90e5f90f0a39372cc5d861c9ba9e0e64cc9ba8e1a29c97e21e4dc648a94f4246689ee50c564a784313751c4dc488870bb2844b98a2862b2a38a794761c2cc629471fc25c5a92a649460d697b584ce97d0bd9594dd5d13f28eb6943324990a39375644a88d943344c13fc1a14dc48ab22fc2860fe61d3d2fa7f830e51b064f45f90f4fc9b8684df9d54dd4713728e4f426e51d590f42c69eb5204b87327a53c6b134428612fd7732404c9632fc57a6e3dd2321e624d32dc16f18a9190f0ad9460c1102b18cbade5b85f85318a28cd34dd5905f99b15b16e34d592ee9ba9e1232fc0eeae9ee9f862c3dcbfa6e3ec16e3157f0af18238651b1691aba0fb26e6989b99b0a15642dccd97e91ade4fd4733c8d)
)
)
)
)
(br 114
(k 9 17 0xc28cf1661672662cd3f296b4846c25cd193356c4cc4baee2dc2dc9788d18a4cd692fc9f8b317b2ee5bcce8bd8b556c57d3f18353ca1a4604b98a11e708b72cc1229992f28c2fa5a4c516a5d8ac8b317657c3353f33d373fc31c31547166698b4870ab257c5bc48cc71a64f47fa6e4cc03d30c5bad2a194b06756f2ba584bf16e1332fc9b87096e31d770aeade91a8e2363fc2be31cbf3229182fc652d213331c5796757cdb01aac387b1b65fac22462cd5d18ea3a7e0e12d29e94328e30a584b4a962c25a53f4bcfb16913757c698b5031d6957d4315f54c31ccf0698cf4dc5a92353c2d52f42c2241c29b94f6b433c91b221676445a94b2f6c28c8b3a2b256cc99812de52c52c9788b17e4dcad8bb94b53c4dca5ab2d282ce5dc932462ce6da9616752d5b2b20d356537675690fd09fb3aaf937306362a98a599d5657907096e34c136af8db0cf136174af8892463f433ab39b6b4a96be826e34ccd12e6dcacaa657c0db15ecb97719e26c9bad2a5aea15f5dca58afab62f634c214db8d32de1b626c6999aaf93f0d31fead8afa96b4812e56c9b0ee2fcdb04d9c925cc31a6328ac94b18e34cb54f50f)
(br 112
(k 9 22 0x1a23ec20c6697e0da4bc9e94730c2fc7f98e21e3ecf70db2be5bc06d34c639a115e62cc197f1767b8fb4dca985dc63aba5bcaca9e0d2ab22ee2c42fcbf8af2344dcdd942ae9eea3842cc71eea185846995d17e7ba969187b92f0fb21e48d911920db52ca9b0a26e42d7d07f9422be4dc85afa2d5391ed1b62846386391b1fe42cb51592be66a7a528698b50578b79592346987e9420f65aa9650c5742345a91e2b42fc9351c284998d32dc284579b67b87d94b46c8582fcb787555d2ce585473dc28cb721654d370a39462d45d81eeae93d51cb181eece89516251ab211a2d4bd91e9b8b196f48c5b9433fcb30af18e2dc05a88ebb8b73069b85babe31c6d9fe19a2d4978bf16d028cbf1b631ca3942146d2aba585231834dcf707b8cfb66181191585231261262cd1b1230d251a8e1472a48dabe4bcbf1871473dc978a336c5d821cbb0ee7f848c9797e3fc6d9372bcfb15f1891aa0933fd770c71a936d5f5b50f4fc16d54c9c9231592a64fca5857ca98ce96d59ca134a9c9b68782c64fc52a6e57cbb13748c2ec23d23236598878c936c639fe30d5b)
(k 9 20 0x1932b62b6c48d29b731225cc18af9892b6b6a7e2d2a997504b98554caf864c30d8925d9717ea582fcad94213f624af99b18956c61ada5f5391232b251c53ca3ada0b098b4fca3a4643cb70a3a46a184bca39594dca593629616f2b29ba8e2dc17e9b94b28643c67c39a8e919a62c61a5624ac96d306a784bc6a87b5a4b095d10a2bc126c48973362ccc186097957459cbc8974e4b09fa18927a574a117254a961834fc163284fd52c18e6946ecfd574a5a8e91851d8b2c667c312a5a9e43cd336cf70bf0624c398357c5997e2be66c58a1e9f95302a6b38bf43d692c2a5816d3065fa7eaf94b51d1b12f2c24e4ae8c742c5c4b69593fc1a74ccb196725e2ce13331c5fb4e73c97abe9f858c358932be9f8b757457cb3ab20d09fe2dc5fa6648c67c639613160c0bb6b096733e2be7fa662cd3f51c2b28785a4d395925d2f28ea58a196924607309326d472fc286b79632d2574b717f3125a4b38be8b4a5e60c54a960c4bba6a53f5749e8c894b2ba59c17d33e52d33246bf98b23c97a8e56451cb196e6d8918a395916e4f44d9b65dcc73dc51c4d9632962c659c48d5f2962d2979590c751cdb26e67833c2cc679b6a38afa1e19e9b94334cfb)
)
)
)
)
(br 126
(br 190
(br 156
(k 6 14 0x45cd397f2dec28e51a65dc7b812f52cbf1a642d171a93223526452f3ac36c669410ea7bac65b40c52ee758ef4dc614f72ceb088b8d31deaf8b09a934a3dd5d)
(br 165
(k 9 20 0x518b495f22e5d8879861d4504cf95f01a46190eb495d15d5e46149d0ba9422b6d2a82326649de1a535258d5b18516f12e3bad2179284649de9788d9932be1a550425e5fcc992325cbaad21755a55f65cd3857c5d5a73156743c2a4648508878a3a6248ca917f0c925c599326288b9232625a5c51792c622e918b32d2da822e9195218a68499097225a5054a1e3bc8bb0a282132d2979036a824bcc910f22e5494a0b398aa0877ac26143bc8baba4888d92f1632d2585a538a1a743c779176149d2fcdb01cca321e61826c5fa2e1692fd2f0b188756cc58b32ce0692ce4b84b9122056943cdb3940e52fc64a2e0729525fa1e70830cc19715a4bb8c195f43c17e5dd694bc4f8146a39b65dcef10f1de28e979924dc28c5a8afa1e4dce13ec3ec51828cc31b62621cad28c515b325473bc918b186151b2ea48cd3aba0ef1ca3b9a128eb48d98db64d170890a345c498fb4dcd304bc878ca2664b85bd692ba508998bb3bc5bcbf8bf94a599b62ee5bcd319d38436cdd8ef2c2c28e29852d4f7)
(k 9 20 0x64c5bcb4ab646c48c5fac66d8b382dcbf366b19a609196d694d88b32eeb78919672ee5486d8e133401abca314e53aa6dab687848c7085bcb394a6dac6574f70315a51caad9752c277817e7585f9b6b096d0ba8976942c25fc18b4ab699f07b8a52c2f391b1ad3242c2d6983695810709ee3bc6998164c67d0085d2ea308638db1ee34c3a8e116a66ad20ed1ee18169425c698c95a45898ab68e52ce5d56f0192698896bcad8cd87548da903dc7d9d63345dcef195b50dd9f51a632b9a2b40bf9612fc5b9d65a42fd5b36c6485f8a316e46ced22e04d326758759ad34cef3145fcb3875b3e102246cf98b22e3bdbb0c51f56d4bbb4a72abaa3845c59d6917e6d86298b3ac0a1294db3dc30659cc9ad2a38352675a508798a728314ceb4a2d4729d62f677a82ad95f4bc4bcb7887ace574ad8ed1d63bc0ba9835bcbf16a48c7db76275474c45dc0e112e394fb0fb34c6d87d83eca53846d9eeb093105fac25fd6d51c3aca08d319a64cef22e43c4c4bb86d9ee2ee8bac63763bc5b96d32e5fc60836c6997e3ed3122eaf810d34a628e536d172eeada6618e0e118e919d643cc18f70a11ee978728b345c2de4bc314cf97532e5fcc992f3ac2ce674e11a65d4f722e18119a649deb4a8e1a63ac3bcb483eca51d6708cf9daa392321658d61117075192758da8ad3b43bc59851d612f25685f975734329ca0d0899504b49ca0915845f9a617e14730e5f8af3ac7794603aad2728ef2c445c7dace629855743ecb09172663425a4d496126675abe1a648c25e758d324645d4756d37)
)
)
(br 194
(k 9 20 0x15d48cb48548cb8c75a472a1e15d69ca99dea7834a326c483dc779b638435a6d9af1c2c9aa6b4a9e9782c2d398716e6d8624bc97166cf72ee42c18953c608b32ea6d8a79de354988e543c624bb91756d330e11aa42c1f162ce38354f71d63bc5b92f6cc1aa7b97571491b261ee48ce28384639d63dd2f6055330617e1dec18f70f716e3ac34c769dea9ac20c4aa63bd6924645d5b10b0ef2163ac5896954c1de3846aaa67b967575370ae99f3dc2467590b06aaa67b8ef4dc0c8b126dada59c529771a6384ad8ad8d33bc3dc979ad16aa9a1e9c86a8c88324c51aa59d712ee6256d26e5e4384b39374e42fe6d99b2465bd690919b63543dc2d4c396e6fcb3aee624b4ac20a12d27d8b726e0eb3241d6255231aa7b9675dc0eb2fc7b9af68432491ad2c1aba31216936d0f26eada7e17725e618c183955315b65c5d5a7272878c3a5e189284648284598bf326c4ad24e51736c14f1c13426bd7769453cc91935a4a996f0a34e51734c14f2de3d9a72fe2d2b885090f0a55a5890b1ad2978b78b4a5ea99b62fc0479a926cdb2ee27cfb16a2e45f9aa19b64c4789f2465dca99a67b85a5171862365c4c3887aa62a656cc38f74bc43c7d97f60c69409d1b5895a49ca2e6d827d5312f22e6d9921866e4585910c35a4e53bd4b)
(br 182
(br 106
(k 8 16 0x123272246a397e56cd30698b51225f9f612345cb305f91705b92e27459953136448c10a417e2bad08820c543c6389b1541664b89d1342c84e44d1b52ea5f89b1b413a2ed0f12e2dc2744b8b72fc7d89b2443aa4e89893f2cc610b18c70e64e822e4b86d21cb187327e5986993644834c2746997e8b8fb27e22e274af18e58a8210f34a2fc4d9323046536c2d228e9f9f62d428eb49a61464fc5dcbf967504c884c8890d3146195691a45a5872e25f8a395317e5c49f850d875a4578b72e4f7)
(k 9 23 0x2d21f6224b4a8e1a51927d8668c9183186d2ad215d1ee5a4a148c694342e9c221ee45c87a4659d4136c3bc668a31862cc918c728e45c6d9da34a1ee68428462c6982fcc93ec6551d5d0fb584b185f9410778c951c7557ceb0b395d36c3a87da8e28e758d34c451c7b8186a0a62584ef16314116eaf9d699862569246ad88b8668971ee36cc997743c3ac598bbb1659c59cdb5043acb48c5a46a3aa61472a67b97f2be1470ea69869a2e35272c669932d2649de1de76a8617e4e4648b30bf30c0b246c316a089f51c8512328e2dc912d20eb6ccad87b8cd51ca10de8b213f57ca39bd284adb8a13f1d62c8491621d648b6a14f16951ca99d61473ac7d90b4fcad9360c348c648812cce10bb8a994f2be56d41272879470174329c25f8c73aced2d44c48b94719209c9d557d5b09cb129f8ad90f1a6c38a39f627e53c5bcaea8e54d230b79312b6a3aea16343c51caf859d8353c625394fc27ec99391476747d5b548c27e2ecae9396241bb6250f64d5b3ca123161755ad8442c64fd8936a48d3134221e2cc54cb0a46baa8227e1323bd5d1470e49532c291a82ba87a1535bcb18a994f28e4e5231172cdb90850afb926a4dc92221e2dc691320c716e51d2321ad08a082de48869342a090b4fca169425cb38a90970da1324d95312330c348a943ca382b6a39872840f6164a125c43c993bc51c3425d54127291a2e3281875048743ca38a08d689d4fcef0b1a4656c85a2e6482744b8311472ba54cad90f07b12e5fb8a2a634aa3aea5082e90a0bf36a9f9472ea3bcb15a4db06d9972ee2fc6185489118654c97166878142919a62cd170db0c195b26254cdb25c2dc7b3bc638779927681163d845146648db1cb02c51b28e30ca134c7d8bf03d943284c90db64c249de2bc1b62fcef2dc16e5f85f8b736c58a7e1690508fe2fc58a8e2462fd3f36cc73acc5)
)
(br 134
(k 7 19 0xb48c117612306bda50bb354315a5412624ccb3961141266af9390a1246a98af94715f306989532c2ba9b60bf25e2dd75091ad23021cd632c259c6055f12f2be2625a5475d4db1927d85a4ba96e0354952e2b4a824c49c97536cd302fd4f2a657c2665f8f75d4db1867582824fcc8b4a0d2224d55a41f63553f584e1)
(br 198
(k 8 18 0x384858db0ca9f824658ad29b89193754c4c4735f513f2d27d5b515aa082826d8eb1ee1ca36ce98b31029187b8db3ec12a2bcdb1953f0db3bc8b8ce9ad57c3ec919d353c2be60d3f29e9c8778eb1ca3dd376942ee7b98309b9533dc7291a1711716d53f2a6b4836ccba2e3ec9b8bf9613dd4103ed232be42c504db4fc9bb3a6a8728ef1d619d5fcc888b8fb17f1527b86d9b93341da56887b6ac9ac632657c3bc758db62d535041232a6b1a6e57cb3ac20db177335410bba82c9a660cd43c75a621f65fcb395f1da3ac6987ba2e060a2e584769a63ecef50d75)
(br 206
(k 9 18 0x2b6778a39d62463ecad94717952cdb1370bd94623d9f2966d4b89670bfbb21b4e993936d4104dc0f6115d551c5b97e7588b8ef36cc90779a60bf28e56ca5b8a2dc779b6b4851d8322e74c9b9690d31260d3304c30de2dc0c21eea0b527d4ad8a59895a4e10e1306758509da09f97f625d92f24e4a58bf9715043dca3ad26d92ad285b9471473ec504c70a0ba651c2fd9f0b4a8e04c94148ca32fd371411410af5a54722e4d9ee42c48c448f728e56c11274d1723648c7ba826d9aa08722e3bc69a8e4c49b93927e2f24dc77846cc39f645c7788d0890c53ac48c699f63bd370fb11a36c77b76a39310b72ce9fad208b8ef52d69392d29ca12f284164b79321462ba4dc0e64a9935a42bd41192a38a59431412d28b8b4826c4094261a8e324ef34c5dc919ee3ea24643d410758da649da0da52813628c950a314b2f25d8c72842853705192a2a4368892fc51c284c1112698c93bc14b14a67d5f2de4dcef2b68790b15d28e324f733462c4c48b85fcc8a623ad4133eaf83dc87a96b396f0779413dd611a50f733e3bcafa821de648a5a62ae87791756c21c67c5fd315043bc4d8d6b3eb48a0b4a09197e45c9798a204c951cdb067cb39375742ee7bac257d410b30bf18a254b1112b49aa1a516259c34c91b261a151cbba9634a2964bd5f50d6939575)
(br 186
(br 161
(k 7 13 0x1864a9533ac6a8142314c91f675a5e2c6858176b49311d63223b46498e25d5f066ad2604b7aa62a652d2f1a90c9584a996951cef169058ca1166649d625e51ccd067d475a4a99231726a9ee0d316a728504698c91cab49de3b517)
(br 165
(k 8 17 0x3b4b7851cc39cf1672f246d5f2de8b8322508bf5a498a5e6d8d9862d69322a997117f18aaf858d9324611248cc8ad28b84b8bc8d209d9734e8785a4db1921862be6da1e34c2fc6d8a38835a52f13e4dcfb0504a52ec698a31411827688b83a8399a62624f90e2d2228228d31dac898612e5a49898a36a2041144f9a63ec5f9920d32a64385a4ad8b4a623281cc549b914121c652f20d44094a315bd15f2d250498ba630e45cdcb226d8b484c5912d2619ca778318c5864d9118b1835e4c8ad22feae9423ec282979262822c26085fc978e624d6926c59cd396f2fe599b62fc2de51c62c29a2e5dcef17e69cd30bbade48c48cbf0fb2ec25e7d8d321e48cdb354f7)
(k 9 20 0xcfb72694d69a158cb896f12325e16365cdb1d61b677a621972e274ccf96f48c5bc66a161b66bc3ac72a62978d0a2e39a1422fc758e515a18677a62afb22346684d695f0cb98957d315a40a364c66a1e1b68bb163ae69c36d2f2ee2dc3223950f57c57ced15f3ec36d171773dd67060dcd326335690fb0c98eb5a57f4c4d496f03ece51b6b49a9262b398b51c5fccf8cfade59c2de31cb49d61923946a8db3ec34c3ac6da4635e67d693dd4705a8c533e75abe0bbae27d9b318a62c504af969102a39de1d616e282304d51411a6324db3dcaf8324eb19a64cef4cd6101eceb1a6648b50f735434a758ef19a67d690314598fb5dc85ac265cc88bbace62c16e2fceb1ee43cc1875a5e45d630d52163b417e648d33ad5f505371a90c498b6bcd09770d489a205232bed28568c09a1352cd8758ed5dcc903adc96b4bb876444b4a6847b8bb9a133e77ac21233e2b0997316136e4b6a1b535a6856122eb195f16159d411171f63bc0f6758ed324324a1077aee66cd68a38e68759a36d57772464cb199f684c4a829b8b7a62ae8778bf17b0bfb4a64ceb5a48b91b246ad821643ce50c899a64cbb8e53bc644af9233ad371b609b86539a7594221ec98b78f71d645cd99660e543c43c9b9de36ca3877a2ec5836d0f22e3dc2dec9b22b3a8207ba824dcc0b3e1695dc99876a6e778314eb0c52f277abeb08c58a102dc699cf3bc769929b8b1abe1de1dec59171ee6254157553)
)
)
(k 9 19 0x6845b89306998261819a6a44591a0f4a08c59427b91b0f715e2ee51c488af4fc9b9f61f631c40863b06859c21662ee23cbc8ec942778c318e384ed050a6e0c69f9470509c27b8d09b52f2c19d60609a6478bf1021a64d83dc7acc9ad2684d3b9a182625a93ec0ca608915e422e2bc5f9872de26d4107b3dcb30ec94b624c18a79475a474c312e9a963dc9c94f5e4a136c26e2c65b85c4a09f6a38452fca98779690ef11e46cbf1a50a991725c989de3ed4b34cb3861cd48c18a959c758918f492350448d6931d3f0a12d218e23dbb0a11d631da5192a38918fb0b188f32e13263a7ea08bcad25b85b84e4a7af218b2b6d08bcbb2d289a2be192504b49b561ccbb3e778a08bc9392fe918a09668b9b66280828ba963ec9c93f0d33bc45d370618d351c858ef22e4fc918b3a6e0459a636d1752c14736a36ce2afe624b104b962268b90b21743287d4d095a19459db5224bf5a436ca585ec811df36a6ec6d59309b20470b5ab49a91a535a1472c4d286a4912fc32845de536dd909fbb2568779477d5891311ad306e68b09c1316d2b42a0862c4c85911226d171de22e3ec52ca39de6183acda97e45ce1234e513f0fa9120691667091a504b897e2e4184588175cd384ad85f8b91c21e86a4d0b9aa08224d31710c126ed29f51792826a4265716d4f7234950bb1b603597e4dc98b426d49906dad2448359672e40bb25451cb91127b9f6112728ca1b626c1b67b9f63429b8e511709b26e7b8e5236150c49a51322c5410c712e26d69314d5)
)
)
)
)
)
)
)
(br 134
(br 106
(k 8 18 0x17ea795f2c2564a597505a57531d4725e16f25c4993f016d615b5472b212e9b94b0bb2debd8b5051a8e45cbf09992f27287824c5192e1a55a442a8e2ecb79f628e54c2ec3a9220a990e4b8b5225412dc27c2a64b96e45c6d8a98b72ee2964dd755a44e4a099e136609a61762e453c5bc2eab496ea38176d2ad2979f652c54cd327ea18bd91316f2d2a395916927ea19631594e48d3dc33c878a793f2a651c0fa2fc4496e36c215476ec3966d54f28614f61cbd93f2d2a3b4a1b654d633dc27e584b49393042e25d9391262c869821c9b92e1ccb7097ae257c9f85b93727e33d9312f2a633c899172ec9b05b9595a49993e4e4890c212e16e448d20b8ad2609390b21843492a09c9ee4d95f2658d060cfb2961dcf717b0870ba4dcb714129612e9c9a6448698b218436c5b84bc6b12e30cb51d41a6428d21893dc99614dd0978224919764ccb70850c24bca597e34cfb22e44ce1)
(br 161
(k 6 15 0x2725c4af8db84917126460b6a12a6843fcb714a28cce83ed2f1eeb09396940629467d9fe30c918d30ff3ac4e55922e3dd6d37418e2ccff0ff2dc978c922e0b6abe564a9a2e699da0ff18e23c8b98a634e1)
(k 9 21 0x624b68a951c3ad3d03b57551c23d4b3fc9f85a8a394b1fe2d49b1525ec324d33dc3245a8d31da6789997d2a60b895f4cc4ccafb1aa785a57d51c51d6f06254f4cc9505dd6951caf8ff4f5a501d6d6b4a64c31d6f51c678ff3140f72d56f06d96953d331fe54cacb0a1773126e8ed2be09195f16ad69472fc4a8c2ab24f4eb0a39ba7ba7e27a1b62d44f953192a38ed1feba96e1a234c7d8f72b45b4bf8a916a11a5185196e29e2c630e4fcac8bf0dd2c2a0ada2c2564a98264b334a6e85997e5b8a90850990990ff2a485374cf0c11461672dea99cb1622dec49b669b0a25416ea997d296ba9ee1592c257cb71822545a8a31a25d404dd532b2ba98a5b4a111a0a996e5096a1594dcbf0448c117e5a8ac98a69854cbbb0a5b541033a615774dcb1ab25847fafa34a5d4304d30b154d5f33c57c564a98c11468798616d2be1ec4da1e1592fa57d0f2dc7f8a79a516f504f736ceb17d26e34a7142d57533c16a5b869c5babe0a307aba8c554caca1e18aa79a617d16d27a504be94b6941663157d5d50f36c0b55d45b5a518a698a79632be56453d8936d1717d0beb4a30cdd3fced4e42be8794b18a2c652c5a4be9472b2638b194b30c30c5bca396e7d8c98c333c5bc7d8518851f66295f16e6d8af95b15f2b2a59312e217b565392a6879ba45c898bd8851692f64e4b71692bc1d44a98e1892f6c58af2ec7d858d4f28e5bc64ca39531f643cb796e6d9ee1ba28c5f8519672c654caf826ca0b12564b195f36c614504a999e6182ed412ea628314c2a824dc9f8b531c648ac9ba8789b90f1460bea8253c8b937624bdac68982fa9c8c328cff3b40bf5a43fc7dac2125a506288798e2b252cbf1b67f8c31892b2214b1a2e44c27e53ca5b265bcb085eca5ac253d83159282619f6c2834ab08ad2958d3852f)
)
)
(br 158
(br 161
(k 9 22 0x2a658cacb1a1536044090a6e83fceb1ee3bc368e13246687b91b22e42c3ec599fe04b88257cb70f72945a4b19592be7f9d61ee7880c928e6255f2825b9d67683525b92a7787f88722e6184bc4f98212e5b941161052af6ac95f15958cb69ba6385b90b0af11e7f9171692963ecf70c89f658460d592da778f134405d90b254c91593c4ef0ef3b4cd0af9692b2778b71ee2be8b9a6d285847fad20214893fd691834fc3fd4b2c642cdd16910b1ee6e9e2187604a591b22e768b485b8b49fe3dc57ac2708cd1b914735ecd9892a66980978f6af936b082dc73304598dd09795f2dc3f8b318631cff15f42c8b86e9ee1fe1471fe6e98e3dcf10f10b742c3dcff1611fe624af9d66883747f96e30c46c5b8ff132639173b4668758f734da509fa7217b362a39413b257d691831b351ca985b55f28ed2ac23063844e4b39e257c10a758e15a559754b50ff0859931e252d690b714a6499f05b4a997642cc915f29654cf1334ef1472a6131182262304c957c18264d6951c325533bcd31d511b3067449796f2c612f28e3bcb742aaf857d6f54cc90f130c57c51c51986699d615f1fe7591711734c34cef3b57512f22e3bc51cb38eb12e0bb0c339657ccd95967451c5bb0eb498e7d83bcfb52c0ed174c71665a87790b09895a7f842cad4fc18e2bcff26c599e21de31c568b32967087591b0c710a2642e8a316e1d64fcb38d2ade58d2f3fc57cb1a1645cdd0989de30c3bc599e2668114769de2dc5a51734ce5)
(br 141
(br 186
(k 7 13 0x62475865cb716916ebd9920a996e3fceb21e638cd03249b3ac8b8b734443ca09312d22a632ea58cb9e2324a90a39172a6a08b6a1e5b9b614705b8ff51cc918631ceb0575892f64bcb38c721e618b7394fb1a50ed1e2cf8b32de17e4c45bcbe9da8b822ed796d36659d5343cd31930e99462eeb496f2c2a592f0a31fe34d5b0bb8ca744788c954cef)
(br 114
(k 8 15 0xd31febeab64c45bd532c20f161c52d613ec34ca996159c2fc7d851cbf21e698a595b1a654cef1772fa52ca9b2ef388794b15314b58452d5d37434cf116f505d10d318e2dc2ec62c7f8fb2dc699ba1f622e699de14b43cb96ec3ec878f11832ee5ecc0a8e5f4584779172ee43d4b16116e16e7587f96a21ca590f5bc6cc282bb8c75841fc6d99d1e2a383846938a5847359d52d6907896951cc998309b14a5844cade5dd590f10c31a6478638faadb4a0c70fe2a44d9fe13926c4c9860bf2dc7899736c3ece127454c4d81462b4e11a6a397e282374b70fb4fc3c46e8b73fcb3)
(k 9 20 0x3d26ccce80ff5bcbd8ef27e7d95b38652d892826355d078a7e302bb875ade2eeadab215928e6d836db32ee22ec5b120f151ca588b8ef70cad982b4851c4d9660b76ccc589faeeb48674ef5045fcb4a96b08d282dc75304324a585b8951867d89c8af2fce10c31fe254186624ff22e5055d0ff52c4bd533741fe3bcd4aba2da575532b222e5745a56f16e564a98cbace4a9b62de56c27c5f8a09532dc518a995d29676a2e15327cef34c16eac95b1522de54c54cac9de2a4b396d36c5047f877a963ec694bf3842cc3a8ed0c328256d0f1de6986a03dab60db1a68b93f1feae8a0877abaa9b122da2a4708579173743bcd34e41b612e638bb1ec5d091282324788708ef0ef34c752b434c779322284a8979171fe2ba3ec7f96e6e8a91e2159254ef07f9ba1fea585b9f63bce10db1f645c1144f9de698aa11726c2d2574ac8753bcb39b62a41f63747517e70854c70a2e22e5f88b9de6987d8ae97d2b254dc5132648cac285a4878d13ac788574dd3ec6d86d95b3125045a4bbaba5847d9de22e43cd312f187282312ad92f2b254ceb1760b79d67f92f3ec54cef05bd6930622ea0aba59c4bc77aa616eac9b617732e59d5316e2fc70c52ca99de27c5fa2e69b0a428bb8c98e12c2335472821de334cb8a92eea58bdace1c243c768db1deac83758154c304578db10a1fe1f6324c9aee04538464a8e1dea0ac21d33123856952c38426c708c33ac77ab61b632443cef1c20ef324709f6acb4a28e33e5a54b1615bc6ccb4ab61173bc5b8878c936c70851ce13ed592a6e288b83ac639fe30c8b8ef56c5dcc18b72f6b387d90f1b6ac887959282a9b0a528176598b7384344f11ba09b374c316112e4c4384bf0a919228c2e9fe1922a50f0648dd584ac96e54ceb0eb21e2ec6698e25e2de2de3c56951c2d2a3ace6143245b8e156438478a967d84e5532b61d634a709b12fc638564a994b3b51734cb5)
)
)
(br 156
(k 9 19 0x34cc195918d07583b4859a6385a94dd5d5dc35e6855d0d311e346d4aee5fd5f2b652c574575832fe5dd6313717756ca587094b58c6db021a610b34c688c14dc564af9ba52d610b396e26ca584bc509467f8a91672a656cc397d2966d8c309f967564bd9e242c56c5f4789b630ceb0f133a5f4ef05756f1dea98674ef30c9b8c98db1de8b90b34c2a612a9b9ba32628c42ca9a6e6986d97752c1fe3bc69a964dd7d385850e12f62faaf85f55f58ca5836d8156c744f68a58b37f5610db21630c5f49b9d60f72a69b97d29670b0a52857c858f73c411e304bb16e5f43c4db1772face8c33bc36c36cf11de76857cb71ee758779131ee42c2a6878f164c758a98ef2fa5187597d2dcd315f0bb92e3ac598c13c4c49a2ba85986e8ed3fc8986ea2e30c0c49ba4dc5796e7591722630ce104d9863c45d81c2ac9463045b9533ad85068976264618a316e3ad750e142c15316676a1e44c85854c6096e8b9a65a81ba5758904798636d5f1c217e5b9fe42c898978b72be36c61857ca9374eb1532261468b9a61595f434c8f0479e22dc7d3bce5)
(k 9 18 0x1d642cc91a62d49b1ba3b4c70dd16d1a66d9533dc32654cc9030c9f23ca988d34c28c618c714b27e51c7b9b634cfb3bc35e62cdd2d227e0ef1d63753f5a45a4708dd4dd771a11ba1ec3487591a62d4716f5641ee708ed0a33bc85a821a66cc778ff57c0db51caf8b18832fd6906ccfead258da55040c23fd8d058c59bfa3489f216155a50f68fb6948537410b6cd692dee294a07d99217613e429d634c57cbe9dabb8b78c19b659caf93709b8a53ac6d8c73b4334b68ceb6677a8242c3bcb1aa6ba827e858bf1a63856907097e31c7d8d09b642c77a8227e1894fd0b1fe6e9ca0d3384769751ca1822ea34c6eb16759130c13ecb52dc1695d4648648c334cef1ba3844fc778ff394ad06d87d8d11da3acc3306af9670eb10e4dc648f754c11225c578c7078aea878a39610d29deba90b28c5ecb08eb1ec3ec57ceb1471e27798221e21cad30c59cdf88b024c6d96e146709d62fe7b89b86498e36c529dea38759170c73bc87ab6c98778eb0c48f1394ba83ad8b6955f0db9d60f13ad912fe5ec5796751d835a4262c48e11a31d665d5928e04b95e7d825c63abe3ed0f1893fc7588730c18b5a4ba91757cb38bb8dd1fe2d4baac2c1856d7b312384564db28e585131752bea9ade0f73245d4db06d8eb304ec98b2c2ac86e85649b8f762c33e649424c4619d6bd86bcb3ac22b4e102b46e98e728e142ca98989692fe62c1522dc5fb5e2149898b3ac1ca284708dd26263a16afac6022cfb584ad96f15919d312bbabed1868cb3ab256cc296f64cb4862c644878ed5ec70ab2316af96158c1b534aa387face58cc5ad2615834fd2f)
)
)
)
(br 182
(k 9 23 0x1891a91e261d3907b96f236e09695046249cac21323fc6487559d38a6a4b49610691522844cb761412647896635a4fcb099d6951b0eb22e34c67a7262831d4712317e9f834c4d86131c5ba821940ea564c73746780265a15d4d32fe33d4105189136c67a7253d170bf9872de46cb388d3ec6d8b38d0aea67cc49a6a385a4cf9f636c63a7e78822ea38598dd4e4859a60e4a7e34cbf3ece10c398334aa38bba7e0c39b55a4d2a8e1712e5413ec48c695472a6c582dd231b630644cdd87893a11326da551c6cc6d89b09b694c2a82bf8674e4989504a9aea0bca7e919870c3b3e635414e4f735457c504215bd31444cb086b415f4fcc99532ba2a6599b660dd56244fc6f4a11e25f419e31cdd342a0b3a183574beac26281e2c397d2be56d4726218928461c8990f1e262a9e15f36c66a7ee289d46c10aa393f2b613f2dc7f8b30dd19248ca084c8692fcc55841524fd1b282ceb4a2b246c43cd322633cc116129e56c61808f2fc3599e448c11c22b228c1645f9666eb4a1463c45481ec6199b374be94136c2be8791760c6a4a09793725f5670a09b6d282fa78b7a375593153909193e54c1e248c5a98e334598b73fc3fc644c73ac77a8637a644af85bccf3bc7f80a116636c6699e45cf151c2ee16a285bd33c5dc5dd5f43c2de678bbaa677a828d8af9820b7aeea08bb9891b934aac844a115050f1592ba7f8afa2e9c87f91b1a645c77a86ba836d1b1592ee584c49234fc32287aa62a6988b795d0324b73bca791358541059d532c256caca3630575614ed)
(br 174
(br 106
(k 9 18 0xc48bd8f116e1a129654ca394635ec98b745c30abd828c2d8c6b268b9e29c9610c594f17e59ca385d16e8ba366982a64fccf18e2fd2316e8581e25a55f14b17e53caf9a62d2858c545c17e698c551c9f85f9471850a6a083d0d25b9b62260a3a2e8d9a60d66385f99e42cdd08d8da92312ecf8b31ba08b182374c726c5845f8b32ce6988d51c2c663863a8e5dc9188d17f32659d0b23657d3f1470b1aea9190b4dc05198e4da8e2de18aac95f3125d5372dc56434d4b09b23612e1624d90b1f448c5f84b8c71264d89f24452c8d91a7899e7d82fd3f2fe16f33ea385b8b3a8e2823753945c584a991742cd307284584d99f28d471a65f9f67086d83d8a31f6304dd099504224608a0b1a282cf86789716734a6ec89182b4850495141694a334c48c2d26792351c2de61cc6b4a625412dc34c5f8a389517e6e8298852d24483d0b204d8b2368af504e109b85bb0a30a5bda55057b1470b494148cacaf605049f9465f89b95e52d2305f9463ec91a8e7083ec5f92351c61425caf1b6a096ebf859c48cbb979177282b394669834ac6a46146a096e0d7967634dd1534dca09c215e0db5045f96ef38709971b471431659cdd11a7099767d391a113728e638a30a094b6158934a34a26c30a67923504acaf62f6224b75d4f7)
(br 114
(k 9 21 0xc586d8bf0c497742cdd4fc698fb0ba9b33ac698fb0cd2ea85a6e3fc2fc9b8fb306a7860c60d41366758ef11aa38a78504b494f25cef54c59c36cdd059d693fc6d9e22ce7d95f1612fa2dcad86dace089b4a238c71125ec2256917b2ccdd0db04797f19a2b4c312659cbf57c09b30c0f6759692fd7d0c197eb38c716e7d8758cd0b7afa6786788d2dc6395f22e6982cc518dd0a32fcff0c31468b8db1a62f67d4ad99319a679e2a3836c899ba34c1fe36d473c43fc5b9f657d4f0eb1a6a98b499d14f57c2fd830ad54cbaa622fa5fc989a32c21c230c30a62cb72fa778619f6c18d99472fe5bcbd8bfabeba82dd3f0992eaaf9531d327e70c8ba8e33cdb062cef28eb09753354108999e45c25c6e9fe0973fcfb0973bc60cb3a7e1fe3bc6786cd7d0ea59c5992e0ea59d3f5a54b46c58c5f8ff29e1fe54d371533bc37e8b89ba9e3bcd313722e59cbf8db1fec382dc6e9b63fc778bf4fc1631466d98745c1462b517246859370db4fc1467893717e374be97f3fc0cd112c397614128d3f3bd9f0919462dc2fcdd11209b3c44697d077d592bcdd3fc374374be9fe8d86793744c3348b94f1fe8585dca795f26e2dccf0d2aeead9debd87f8ef077aee53cbe94602825f47f384bf1ba18abd8971a62eca31592fa3166b54133caf867aa60ac97e374a33fd370dd11a5f5970d31ba2fd1b061477aea4fcc18db5043fc36c99374564628a9234b73ad39)
(k 9 21 0x36c648304db1ee0db20460a8e19d6ccc590b5a428e36d8b53c5dc599ad1ee6bd372966e8be8898ef1b6324be96e0f71a6a59530f72ee9f8674c396f0b39ee36c8592aa094f085a826253f3925b9bac28789412c252c39262d9d13217f70c5f91326ce99612b617ea785fa966e82fe754b3946a588b8ff5f416f36c649de262638cf5043fc518cf1892ee9f95311719ea09bac28698758cf1a651d412be16e5dc3d852d8914b5dc8b87b0b722e34c678fb504a9b0a6e90a8d845cdb2b21b6a08e115930657c226bb95f1fe5647ba6e2bee9828cd31ee1a92b2504f70db2f68b94209bb826955922453c1f8a32360f71a517e1a4ff5dc65d53312504b707fa6e61ca09360831647f88b0d2184e12542a653cd311b59c548ca0ff1a535ebb8bd9a566cc395307b92aa08d622e33c6d8ff30eb381cc1ccb7264698492cc85614dd4e460cb38db1fe13e1fe4a8c18413244fc60c214db3ac4fd0b264dd033d4734ca993f0ea9b63ac698cf226a0821c489423246241d9a63fd4b0ff19e788a098e12a1f63fc8505b91a1ec27e5b8fb19e0b2764ff1b642834a75470a8e2ee9f8925ed6132405f90a759362bc598bb11a348f107b10a2c2b395227e2dcad94135219e45c638925087f83fd4f31c2fcaf9d61832cea39415ec3fc548d32f6399326ea36025d4b33c6483bca334c51ca0af631d1b2b436c5c97d0754db3bd4108b94623c569e20f134c1522bd3708d1322263e96e25ceb375393140ef505470eb1923bd371fe54c5bc33cf12be06298933d472bea08a0aa61de282754428f133c648d352d1b18211734c6d8ff0ef1b6a08d4afa9caea0a08f12967d59d0d33b2b0a361fe3425dcbd953282282638cf46c608678db1e25f5395d4cd)
)
)
(k 9 18 0x2be26e48cd28b551c51c15f3ac77a8e4f87b2dc4cd530ef52c36c34c5aabe1a6a58ef0bdafa2b6af8d995f1fe43c28cef52d5914b54c584a990f4cd1b0758e51771cb5bcb716f65caf8ef56422e3fc77b8634ed88b521ea58ce96113719246c6da9622678a8e97812f2a6649d6af94b22e15f45cb09a610a294ef246a18b78c719e58cd99672f657c6d8ef0bf97728cbd9672be062b4a316c497b58ca38d78b757ceb0d78639d659d6337a744db06797b3123126dac6898ef4bc644b7947061cd79932ee2d49996f2dda51a62de7797b5842a66785bb665dd5f46c2dc518ef50d4109baa61a62dc3d9ca2462966990f2b415a264e50aae68a987d1ca36c4a8ad043cdb1531b6759362b55f1595ec15a59c5f96f2be52d1734c54caf94b051baa698518d33ac7298a1fea19e22fe2ee33c7face58c4cc51ac20c539a1e8f14026e5595f416357cc48314e68c496eb196f06d96eafa5e54ceb2462a62ee3acd2abe878584a9b9a224ce862cd309726ea999e77a821431d621e34ce697e22e4d8e51fe3344d14302649f17e8b8b734c952d539)
)
)
)
)
)
)
)
(br 220
(br 192
(br 158
(k 9 17 0x2c6d286956903552ca9b1218d16cb19351743fc2eeb1a1634ca389f9693bc374708c93ca52ca526a5680f15dcff2feb196708b8ef28d4b5d461406d912b4b4a0ef54cb4b0a334850324db43ce58b68eb56c58d431de51d750a38619e219e329693947095a169394ad9a52a621e1b575624aca5e0e184458c286449ba3c4e5043c8baa651d6d069ba658da529633e19e2dc6390f2967d96d34a7785bcef22e59cb194b50d7502b487aa656cbe8bea8e72895051cd36cca1aea2b6615a56c43842147d85a5b52fa29dbb3a22cc6e9ca254316215692b6d2832aeac4a3617710d56d3721e52c694146708f710a63430ceb1de9b82b2d28d292a50a1e1c233c7f8db1dea5b0a0b194b21e18b4a2de59d8d2fa52854cbe94b33c34ce108795b2b2694a11126e834c893b4b502acc31b63ac36c7797e1373acd31941fe33c69a965a88b99735a694599432fa6e9ca0778adb3e728f71b63ac698ca1431a63ad4b21e1ca34cb12d443ca5834c679462dceb285754e4564a594714b2b256c30c1b63999f3ec36d4b19450cc49a504d2256906d19e0a433ca90fa1f642c879125a9ca2d22dccd016ac495943ce50db51cd31892ea43c5a54b19a214699ee14325eb19692b62b24d4549472da0b52855b33c50c308a9142638978bf2b250ca38549752c64d4a1a966d8564b6a8e699d61772b66249f9d63dca390b0b397e4fc4fd633ec2ce56d471ee58cd3055aee66cc19472b6a59c22d605dcb58ae5fda530a44ad22a4ba96d3bd25)
(br 154
(k 9 19 0x1592850f1332b251c5b4a3aea78843cc393754c36d5918553c634af97d33cef1593b4564758b396d3ec2f2d09af16eaf8067cdb1d6609873dd5318642c7fa460989422dcef1feafade30e57d630eb2be3063d659cc115a6188b8f737acd98952d4314b16726e5fcf696b0deafebaab21c2af9792c616752c52d5f216be830a6d8e11d633c91a9e1d6a3ada9286d8c90db11a128918afb42d29c514b6143049885f8f73ac769670d31533ac3d8a502ab0a294a116a70814a7094263843caf829e638f754ca5b0a694a1048cc31531eca1072609b64a843d3136a52d9115f2de12336c6090f54c98864ccd92e4c58518527c5d1a910f18618667cb7b221bd43c61b0a14a6f4bf96f3bc9b8eb10f1de72aa613754cc4ac62de1a6834ef1da39452ceb22e4dd5f15f26652cb196716345d4320d1931d6835791676a5475d4312a595f322be9fa06450d30a2cc759ee39452ce890b3bd532c657c0c357d913b43bc758ed14b6f40ed52cc11bd48c728ca19e53c769171fe394b51c12345bca98dea961e531a608cf2be7794209194252d851da704e15643dc7595f1c233ca19235b40c33ac30c2e98261dbf14b3263acb68de982c490b5f539)
(br 152
(k 6 12 0x36cd69872ce21e3bc9796b53c54cb3a967eb0a3346e82966d4c516a51cfd5f425e50cda9da1da7e837a768ad50ca98638b497d0508b93ad472ce6990f3f4c506d90d22ea98ed6156d)
(br 172
(k 9 22 0x57cdaa3610f3bc628d352c998a595f50c9c830c368ba946a591b097899a8e43d4b2be2fc4bc5a4af90f34ea58c72ce51cfb36c3460a352caf99e305ad2ea668a3857cb5975304754cf99e5a4ef34c5aca38fb2961cd35acd887a5e10a589b67b8754d29bd284694a38186a58fb2d25d4a10a1294ef33c14b1b47d822628a390f26e182918a394f36c2d451cc121e619a62fa1ad744beb4a19e4691275826e3bd4b272369bd0ab3920c72ace48c9a5e36b5a17932e195bd6942eea58e69fd4e41ac7b94f2725ab0a0bb9792f62b5851940fa194568da0f4d2afa2346107b46d37abe8720c328e1b6ad8b30c4296918cd0a4b10bf9331f61862bc5d8d31d646b5a6940da7d95b11a6957d224e1494146225852f21845f40d634c652726b4268629ad1040c8da08d4dce292f5a4ba9851696f425e744ad8a59ad272c29b569433c1862fcef286d18d319a4691216915b5f4428cd35ad287d8d319e5a4878ad2341ac699ad07799f15ebe98a588d22fa10f33c8d10a308c28890618eb224bb8978afa6e25ea1b5a6159106511a18839043d4b28e4e57d1c916ad696270a4a7298d1ba24a36650d391252ea24a34cb51c1214519d62ea4e4ed05bb0a5f4a19ba1d6588224c297d494e11433250d)
(br 156
(k 8 16 0x2a658ca192318932252cd2943143322af8bb983286929d62a6668ef0ad87595b7346516a7284d8ad39a434644e68869cd2a4b53b4624ad9a530a0ed56c6e9172160cf3b47e98a1b66b45fb4a1daba84ccff494374678ed4fd5f1853062d61c136eb5b3633c46876a5e42d5b059dd51c11d6928eaaeaadb1230642c42d5b12536668d894fc18a7692527eafa1e2be33660c16659cb53b43b4db56c6e8fd48d6d092b163fc24633d8b57cb782be305e5494d4ace07795f5d5913b4868e585d1621d69790b0eb1de3846e8549da6286d8e11d65dc6f45a99e92818336e68d6b795bd3425dda553d7d)
(k 9 20 0x9569452982174286d28b53f44bc56854c8508532666ca99c23bc3ecdb0fb1ee19764cd68f72cea98a9abe9b8978db22e48cb39ad3465bc04ecb9af2fe6b55f0cbabe5fcc9b36a59fac2897828edab26624d286d4d2b2e25e6ccc1a6ec59630d99ca51cd8ace57c6d508861ce12d41926d8d33154f3f57d053caf8ff25ea19332b62be6254b27e6d86d99e25e4ccad93f3344bcc48c33bc728a58a59b634c72b7a16a12f52cef1a659c32e58cc1a964ccb39b61834dcbb88792359ce50cf14b36c7293757c2ce4dc8d8c19d6a5ab6be825e59d4b2664dc9f90d57d854940a31eea19ba4bc25e25ea1b8a768284deb8a2cc3dc142e29c2324eb06392f3ac879da7e85bc34d6950c312a792f0374550a39523848515a8d87f8eb172a1baa7681624b9b603bca136c2c4bf34c428b9152087152978af1de649d6286599fa6280ea1a5ad075942224b519a7e86e8ed1fa60b4a15f1f67e90d0bf8c93f4b5a661da9fb0a06cd332c65f8c7176304fb0bf33c37e6b53331233cef0ef0f719a59d690ef61434ceb1c224621e3ac77b0621ac49694fc97a9e1c118e7f90b10f3ac918d356c31257c5489736c5a9231de3ac14f5a55f2ce3dcb592334d4309face3bc7595b0cf2b64fc4fcef57c91a8e92ada1d648c0fd6b5230e99e77d5a151cb195b021a6150f36c758bf9ee45cfd11721aa192f1a1246a38f154d75)
)
)
)
)
)
(br 172
(br 154
(k 8 20 0xeb5d467d5f52c5d53311a31a5d410f5fc59d9316f7c43bdbb15f1ec5699166c6ecc99bd3366348d0878f131ccb9670f145cc31857f4871cf16e2de3263be68d6f6f467ce55fcc585fc67ade19f18678ace234e5b1a13e21d757440db3dc2fe7b96f1d643cf111acd891875a1e52cba986599a54e4176324778174cf3c47b9824f56b0918eb57ccb96b0df9d13dc67d4b5fc1e2384f72be34c99acea185bd371f64cc33cf70d09ee3ec5d4cfa964cc5fd433c43c4244d09ee2247094b644d5)
(k 9 23 0x52ca38c7029634c9bbceb48de91a6a8a53dc4bcb5947286634e1059aea4fca58ba97d11a715393ac52cbe8c902ee0f4e12841935dce118a64a96de85f4c2b8225e17e56ce09855dc2ee778e157c705d12f2a5b4a1bb3442362044dd9f38418ade87799abb8bf9833fa7045ddbb322b69421d62cef6866b2634c8d177306724f6abe1933bc7b95f52c0eb1ee3262fcef70577694bea721432be21e6b56d06db5a3bcc528433c6d8c9694beaea03557f2ea344b39773dd432be3fc8d8d321e0cb9771eec5a961a352c64afe34634ca1abe5acef02ea64a863bcde9a52dabb90f0bb992bf95b3ac5dc758ff2ce9985dd4b2ea2ea62ccd2be2ee16e1895b3ac5ac759a61d67b8d54dd694945a46294331a1126a96f2726e89c80da5089131442857c778d352c99b0a4343142a9925f57534a2ea4fd6d3b426e694308d30ff4e4a19e222410f2254b3a214b225bd39204dc5591b2be3fd772ce4682a5f5392ea37a5fcb58d1abe48c5b84d89195f4dc7f8478f8a6e77830c49be22cd2f2243bc2ee618ff4dd330ef102382d287f966a1843cd31c13bc6284491a1fe3bd432c5694946e9ca31a070b2630c34d4323610a1de3851b193166a182a23674cf15a4e50af84295f236e0ad2c29c90c2ad2d28695770e531ab388d2fa9c88043f8b716646d69272236788bb92f306d2ade2ce5f4af81b45d8bf993334ef1c134a758214588e98892041539426e284c2b266dcf6866b4a7bad233e5f5c94953d)
)
(br 165
(k 9 20 0x684e5877aee3cad286fd3524a24ad697759c4d56f0f10e534aaf95b057ce56452514226e3dc76a1a0649b63dc69b365f459c92ab615b6f56f1910f12fecd8c957c1cb36c698f759cbd95f34ee8857cb795b3c4d54d5750c333621e30cd5043cbface60d3521a39461cd896f5f5396140da6957730ac493119f1ca11a0d119a33d5f1ee3950f33e56c75a4a24a428ad8cd34a5d4a3069aea394cf95a2ce5bcd8869aea67d1b17750d3d0bb92f34a59c17f795a52ce6f49ca1a4f5853226254101f6af9473367e850d5f67c33c6497f1aa9886ec7594319e3555f5bc4955b12530a3544955b2ded287e8c90a134656cc199b6cc6aaea9aaf22be5fc45c3666dc8b9673166d8e11d6af9fa1b15dc6d9bd0498eb5dca38db4344358b5d40d30520c4a115a32404a6d8ef19a5d4a51c27eafa25e45c43cb3abe11231470828eda97e1b6879374023bcb15f426ee99793427c5753941ee1b33bc1ca3f5373ac7bbae2ea4fa5e0779973ac5f99248c5d4fd0c33343bccb9f63dc0777a4d98c33bc7b99e25e43c778b10c318a6792339450c629aabb86f4e29b533c698204cf3946a83a6c596621cdb6241862fc349f62042fe878cf25e6d8d30c299f65c4b98b0bd98674d773bd5f4943fc1cabba2e1ca56817472bd227c316cb94774c1de2fce534a70a361ee0f73bd771b61de286728d357d254f569)
(k 9 20 0x286b7a4617524692b223847697d0fb4d46e93727a2eaa083f462b4a714669311770ef64c66864c619b63350d5d46943acd28919b125d9f1e706b1a6c9836c8914ad2aea214e51ba2863344345fc6d90ad287d89717e0526951b042b4a2cd433944bc669a51d339486aea9e87587d8509d612e48c778eb3f4c51ba3356d5a459c0d29cad99faba82ea7b4f09a53f4c51824956d0759a521a3c5750d290d5a41d634c768c94347eaea070a2e869aab682ea7792f5a52550c988988648eb2627e96d24a1e21a135e4c4ef1feb7a8635487a6a1755a4999254dc26a3fc92a465dcd281ca4d4b3b0e68cf10ef24a43475942ba9891ba9c850c9992319e13336cfb1aa2461b64bda519a72a4a374c690d036c6786a30e3f4668d15a436da51aa9290d1ba3b56d0ef4e53f0971220fd5a42d28698727e3c4d55b46e8ed05ec699da36cc512aba8678870cf46c35454a1ac2a8216e0e52dcb78bb98b695691770768cf0ad3950f0b71ca75aea3166cc759c31752de395435a52f0528c950d3f05a4db9c31a677a1e2d2c383d274c349b743c7fd875a4e51434fc70a4a1872de34c19e34cf1142baaee1e761da10853ac9f98d18b625394f55f097ad239410e1373acb6ad29290d1da9f93126a1e22ee45c3944d8d11da878eb1deba8d283c45dd0f3bd7546c624bf97532657c1c23bc6994746db30afa5e98ad24fc5a4be97727e21e19f17e34c893a6b49ca385254f4183694ed0bb983236878eb4940aa306de9fe9a886840842c69102728c52da0bd91e7f8a34d4f10db19e44c918cf8a3434a15d41fe9a9256241a6284869255dcc18e5615390c49854f46293909ca1ab68d55055b)
)
)
)
(br 227
(br 192
(br 114
(br 126
(k 8 20 0x4bcdb2d67145a95b28e2f621e33eb39c537664c7792f52c51c8b90f56c2dcc99bb2d64bd3712f18a59d4f087a962dc9b843c6da5e1dec9aa621ecd84bc6d96eb5b0a50c0b39b62e50f1dea594326e92898943635690ef0b534645c698ef52c9b8af8d2a964dd4708795aa9a6a21e3ec5988ba6e3bc34c70875132a781ed4b26e02295a5adc1352494b122436c3ec5989743c9b8ef6843ac1f6698c54dd470bba9e22e3bd4b28e2a652c628a3ace28ed6a6e13752cb35a42c44c82fc69dad224518b4889132589a62d253c2c9c246aba34a57c5a8b395d5a429e51cd31de16675a6e0c524a75869a2e53c3ad370b498634c449dea59435843bc59ca5b0a6742247588b9b63bc9190b5f539)
(br 174
(k 8 16 0x1ba5f407a2fcb95a41a116e58d0f1fe1de6346997b3c42ceddad29e88d1c52eea78879891c23345a46eb460b319e87b2657d3f2fa1de65c0ee6d8bf1fe27e708ef2b687845c778ff674e2ad2a586247096616e27e2dc67966b4866cb49667587f99b5ed4746c59cce88795f132e687793f28e3ac890628b11a759d4f2b619716e69c34d933ac27444af61668da8e1f60c51465c9a343c698618fb21e9b8d998334634cc99dea5afa3123349e89f94f09eb0e1de4eb821043fc8785690a628ac91a588618cd27a2c84dc4e865704628d23420c33bcaf8f634c895a525)
(k 9 19 0x2ce52ce88b093925e146a5afa132224b521e29650cf1177163564c490b2a629654cac8449a71c2b393113f14e3bc34c70ab65843bc69a962cea9b762d23c451cac8b4a96c5856c8b94b1b6878f11f45644c94b3eda505fa961de54cfb0ff1de7893a2962f634cf12c2e8856d972f6b1a3619e58c6245ba1e2fa7d86947097e6243845b9f643d690a91622244c96a0ad28e54cef21678a5e11b19d564b39f61ed564b39e20d36942143bcd31e2ce9890d30b65686eac2b4831cb48eb4fd6309d02b569675772c6a5a8629634a5f4b387d2863282a4bf1a62c44c88914e5a8b089bab219ea9846c5b8db45c7face30634ac3a866ea729e80ba2c4c553cb38ff09192f1ad5dc8930a386e08a1b7a177224568b73841f44c8690778e12f63d8992242244e962be867c6d0ef1febd81ed0f2f6d29e11e13821a44c83bd7b21e44afa33ad091a28628c22443d2313733cadafa614650d30fb2c47f8b70fb2241fe599325aab22962092d4be8c5162acaea28e61cb384fd7b33e31433c5b8c325e51ceb1a642c77a6e21630c60d7717d56cc293f57c0bf51cc18314bf4bceb18b12e4fcac9dea58638cf2be34cb55842e443c5394b62c52cfb2862ee11233ce1ab252c2c2a59d633a34cb3ab62b6d0afa1632b6beb9a1c20eb27ec58bf28632b221431a630cad93633c224bf2d53d17d30a1b650c8d90f1fe9e8c385c9f16243a83f87b0ea148ad13d33a4284118a3627041043bca1ab2ce9cd234b118513731243c7fa7a2c8568852b2274329c513d624628d21de3aca18d895a34c16b6f5f538a6847d434da14f44dc9eafad2912b4a4a2ce4f453d632de10f1deac9470b7a1e31cbab3a2965ad7d1a958c2d45f8ac99e3ad3d02d06d1944690a92827a53d7d2b2235252b44f4a18548bf1325a88d2dc33a194deb2233a9188d16a0ad322698698eb15a3bcc992552d7d4e535)
)
)
(br 146
(br 109
(k 9 21 0x2ce6742c899099704308af99e12f4fca39f637a69429c5fb8216e70ab22be33ce894b272ba859d7f21ab0833c7b9a614b27e7ba461722b257d8b43c5f8a58de93d564fb1d11cd5c41f6609862da978e1312868c196b0d4a4643c3f4bf5b45fc678bf73421e7093943452d3d644650ef03e9362cc33cc5172878274638b31464b8b91569184bd4b28e7d831c758fd15625c8907e9122e44b94a2743ac4b96e5f85c8698a70cf48c58cafa1ec58bf0644fd2fc5cace28e12f3054b3ec21e1fa97a964e50d19407e94a5f8a72243a8e11323140d6ae91b0c52b2a5b8214721659cd32be43ccf19319e48cb19f61f652cb90f57d1632b64fc678b9139191162a78ef1472b62e467abe42cd3133061d5b4e5891852b6af91b2c64d46192f2ea2b653d592ba2c63dd3d1332c657d3f43c2c6a195d0c119ea387dd5f27a574a3a7e7d81eea395b5741ee57d592fa9c94319b1629fa462360acb4e57c972ce8793f14e1750aeae96713f51cf717f2ba1a6af9de4bd4b2842b2cd95f25e29e57c778c99fe4bd431672c258ca1897ab69e8529230c49d63bcbf2b69f8588c321e17428d2f1431a61debe97f3067b96752d69)
(k 9 19 0x142ada7250c65cbb9690284270726082b9c35a53714a052ab250a1e0a34dc1ed772fc50d0b0c894267411acea7a5fca18498a31375ac979474fc25e19ae097f5645185fa7a529c277830c891461824fca11691865f94313721e2d41663f94226624c51828d3926e9182bcc3a6e2d4b32fc294c509fa6e7784fc919462d4af98e709fe15d43c598fd16a28c918bf98512f1462cca3ab25b49186ccb596357caea7e0a527e57851d3f15e5aa7a5f85f8af05191a598bb0a1294c53ec12329c4d848c528f628e5a9663bc48cb702bcfb5dc518a58b52cc51d3f15916b0f64d49c94b2bd232fc4bc27c97a6e48cc7384f70a793956c28c56d2343ca385198b21e7b91b1f60fd3dc518b718b48c5791b2165981f757d5929650c3f44dd331465eca5a8e5a4c13bcd314f2d63ecaf8bf13915f336a78b7a7a51cd303e87b2d628e53cf716b4fd3714734ca304dd5928eb79866789b92316343c978fd16d2ba2ba7d85a966296868b683fa72574449a12665097e02cb5a2548d09b8872c6518b7284c50c314628e1ac438f719b53cad8a7a5e14f25ec993f31617ebb8baa8e5196f0b725e4d56314730d370bf18a5fcb197d26a2ee13d25e9b97728cb1ab687827e4dcba9355dcbf89ba8eae9f615d51ca793548ccf0e0a4612f16e508b518627e7d92333cc70ad96d10e5bcae9e71f652c19e30d5d1752962fd5b2c25bd370bf16e59a8e16151c9a93928652d2334ceb)
)
(br 154
(k 9 21 0x918352a65d867879ccf0cf45ca134c618c90b399e45d0b1661535bc7b8ce93d0894c45086743d564ba9a64ccef13129e48c789da22e2da51cae93d5f454d8716f26653d5f36c51ca98a98c395f1d60c114aa795f2b299861d171ee4f5633c40f1192609a14cccf8eb09730d4b0ff29e4c4fb0f722e919b60b133654c918b313e7b86d89f3ecaf8b7a8e2bc186608afade3ec5dc7ba96778b18468705dd38660963564ba8b927a8b8788db14f2de2ccf715e0ea64cb79de429a6058cafaee54cc93ac4c4af9b648cb705b1da568a9852cf71fe569c2a182b253ca595330457c970c12a66788517d2b4d30a596319e43ca79a619ea99d60bf1a51822d559704a984c8b696a48ccf3b419d0ca634c2848d435b49964460852ca998233c1bb166a98ddace53cb6a1e52cf728433c3498718252d7d36c2b4429a52fa70a722861425d4c1053286448aea6226e29653c598b91472c653cbf32428ea1986758a38d2864aba5d45d55334ced1b52be51cce9a519215f3ec30c8b99b52ca3aea4e41c9134daafa5fca38cd992ae81c5285f503bca51663addd37ac8aea4e55336c137166f29bb2d66a433a369922855d384fd)
(br 126
(k 9 22 0xa59470a9aea614c1050c932fa5ad772d251c50cc145c16946ca1a960ea6099229e50c5bc4aa8e52c2a6ba96929624607daeac18b6a6648d472fc13e508af16e13e51d4b14b0b74ccbf3bc2fcc707514a2d46d4d699f18e2a666cc9a9e26ea5b0a16f51caf95b2c653d6d2ea979922fa0628b519c5197ea38c72c6619d642c2a6ba8b5b0a0a112eba992296574a99430b69422fc978a99712143a8285852e25d4a516f25e5a992759ee0a3afa059985574be93e4e54b2ea2da3155f075a8e5f9a630c0c545cd331c97857ca992e14264531175304ef09c9532eab695d43ced1390a7875498aa65fd5f1f65f56d10f2fa9c814664afab08c39b50751bb5f4b10ad8bf5b4a15a45b42e2be9d60bf942a39430a15f569166d287a56934e2d256d6d26650c5f4d2a72ce85a4879392623aca11928682fd7d2d254c34e65d0f1a145d4b0b895332547574c50651421e908db3a64c97a9651c2ead2296b09395f4a50c98a98a6b48fb0978c996b25e5fcb1a9eb496d4c4ae95b2c21c517f1eea98cd94f64cad96b5b454d614cc32659cd98cb97f2ceaf86997166c3dd535a415346cbf9a757d5d0ef32666d6152c9cb0a0979f6af8c8a96584ae89791756c16e878bf9ee58443cbf87bac259d4b2864bd53064a96192af9a551c80ca38a3a03574ad9615f57536c16916129eda8a593128e6d9395f4584d29da52836c8ba9650c9b82c8a18c13bd5314b26e7b83bd1089b52c36d5f5fc5c85c9daba8b5334694b0857d4b2fe10f52c9b8e69ad0cdb26e08d68d6a96d8a1954c1532c631d2f1eea7ad6b4b0a1372d5391472967b44680e4b55a49cafa0a72461d61abea0a392327242bea5f8a39422a6de8e2b261622fc53ca19a5285691c52cead89789d2cc16a3b5532d64e5855b40e631ca10c221132485574e1)
(br 174
(k 8 13 0x42d3f2a63866344299d1c133ab4a7a1771a6a588baa62ee59c8b8b196709f186b59537b45a478b3a9ea362360bae287092a0a596659c98a364282bea59592624f51b1423c59d3b421653cdd2a652ce69695843c4af86d9611a63ad4b03bc65136254f10ef4dc508779cd0ee9de65cc92c61dee898946c774faac29eaea1473ac7f8ed13f2a651c34c7f8db52c2cca38c909914298afa1a633c508ad3c464cd18a30234856743d8992c2a5953043dc51520f4994c426478811a3fb3a584c951cdd46cc5)
(br 134
(k 8 16 0x1cb312a793d2b2161694584b50758a31da4fdc50a1162c488b8ff0b09fe4fc8b94662ada312694a5a7a5d5430b395943ca586845a8a51fe5f4cf18929e6d8a786449baeaa983fd5f584b73ac314c29592a60ea25462854c7f2b6549462da428f09cb143694893742dc1e8b5021ceb2d4be9122e4ed4e427a16a26c428a74e4cf28610f31230c9b043d3d254585855a42be56ca78cabe854cfb3241a53125f4afaea294c2a72508a58649612d24a9666d86146509b14a274b51922cc509da07f98630a0649cb5a4487d3920a993f272b089cad66d5852144a9ba6082dcaf13a29651854cb196d2b22be9fa1e17ea58c905ba1e899da2b253cff03eda530a2dd6921e52cf714b334169362c28ba1695b46953d62428c89ac21b10c217e32b0a0f44690a70a5e1852ea3150f2462962dc5d9c229e898709a618d14b28c54b0a50c9e9f63dcad)
(br 110
(k 8 18 0x8789c97e59c0cf146a395321e4fc45d4336c2be8dace2fc37659c519520a37549934a9c98a166584b593f6144fc5a45dd4b21658d430b494b2c6a1ac228e2b252d3917d16e6091b056c9faee5acb69632fa52d3914746c2d4b4b125082b2b5bda6c4c49f60a5a72304c494216930e2b96e1775a4a596d2c6ea88b96916f31251deb3aae1a86d28694ad9536247b44c95a0b496e64cc6a86352b39e95845dcac97d31229656dc14e4a51632de4fcad91716b2da694b18b584b99f36e9b8bb96b694b1b822b252d8b05ad37565af0a99ee3fc72c61ad61c243d5959d390e09af1f6bb85b50f54d1b6153d)
(br 158
(k 9 22 0x21e16350c1a6a1ac275833cc1132788b48b4ac2708ad83e23856932429ca95842fc4ea721d64484e8ed1e20f133c7d30434c9919d19d0db70cc11590d31d63c41f4db066b861c8ceab260ad203c52f1866d8eb304bb93958c6745a8ee9430ef1c2b5850e1166c2eea19bf336d69895a4c3ac2236684bb9632864e54b05ac9c9a6384979421a6ceab64a8248f119a28656c448d32645a88a09734c708709422365a4609e227e3b4608f12d4385c11545acb495b1692fa3aa52d430fab0834ca196a3858914316a3853919426e2d5613121c26240d336c7792a608625693ac58cb5b42e18a18a11c15f4c4b521393121eca156c751a12ee3aa6fcc48b721e6d8788a19de564769a13341923b47893e6987f8ed1e20609d64d992334b5215a51892c20c11726d86d8153ac312309c2b485a508ac232861ca98a92166d80ca608ee90a7799a3ac709922ee21e52c2d66099d3127d9b610b58c5b858ceb28c6199e10a668674a1ab252cc48a599d584ef1892721424e54b2867681f56133a4e4e169416e29c508c93ac4e4509c25a94a10f6bc54ccf1634c4ad846c54ca59a92fa9c9423ec9886494b50ceb07f95b2ce4c487a3642c978978ff1d6a19e22da52cb09de22e54ca38b096350c262ad94b65c3c4b1a162861913ed532fa51cef045d9b54ca3adaea83666d5932b6a98a187d9a535e50ceb1432c277aee2c64dd6b07d85528464b062a658cb59a51a56c5d113704fa3630e52d4332452da5686115d40f15bce191746c6cccf8b51e258d2f00c9214fb382c896746d0f08ba365fcb5b3625e43d371a51da5ec27e6d9de0b4ace5dd1b2c6698648a13842d65fd6927eceab20759429b99b322565390758ff1e231c6da1e1d6c38e11a625e25e758509c29b8978db0ff1a6b5ad20e161cb4acead846cd308daee708db52d85)
(k 7 16 0x4fd8b26250ca99d648c8b84e48b9432a6af9a60eb50cf10a143c3240f4a10a315a7898a11766c50d5f30e43c25e3fc7793352c50cd097719eaf89793343d59034cc11d656c67875a96648af852d1734c668cf2d5611430305e534c5488906a5b44a96a9caea057ca79e24289d46c97891ac221e34a3c4b0854cafac2698ff1d6a5aeac28918f121e2be9fb1a11b51c9c8ad8d2ac21597541e8b53529c9715d57d)
)
)
)
)
)
)
)
)
(br 172
(br 154
(k 8 17 0xf74943542fe8799f6f54b0a5aee9987b8b71de69539033cef4e4708d5634034ba2d29c13044b8fb0bf9ee57c18d4e4a596f644d293227a704619822dcdb139063a6e3ecef33c1172eea58ff50c9b90f19e768c88bb1431c14e4b714b272574b595a7094237a634495a52d650c52c9b8b58f729650da516b22652d9135443c67ccf286304ef2340d331d3733e4cc30cbb88d40621e31cdb15f246678e504e88d0d43bc638691f43bc6d92a2c40d436872e88e590a1672965bcd2c12c8a7217764c4cc7794a70c4e5a533e2ee67d4b1d1296baa862ea2fc5accf8b59ee43ca5a6e50cd53c45bc3d8ef33e070a1e67cb78d33bc6da4a50cc9)
(br 146
(k 9 21 0x10f26652c52d4714b4bc2fc8d8d102fd4b5a4cf93321e1331ac644999420baa9650946183126294519428785a47b2fccd30c2fcc518e1435a4878b48b725e60c12ebb8a524ccd324c28af92f0c9a66a390f36c0b494b57c8796f28e61846992608609372de4b9a62fe57cb7834d6f4dc978cfa7251ccf3bc1375a4cfad65bca38c88a189994b51c6990f2d62bab3b3616d1a668ca11c134634d692c452c87a5e6d9ee2d22ba4cc16b5bc9b4dca585fcd290d5a46993350cf735434a3dd770e0b92be846d0f33e3926394727a2462cda55bc16f4dc3dd4b2cc2debb94a56d332722de80451cc934a2244dcb791b1fe3dcb3574e1099aee2eeb583ec91885132d28bbb7a177224999c22962de52da50b78ff4dca59231a69c91ac89751e335e35ed08bb83d38610a34ddd11ac88558d09362cc5dc918d31f66287f9432341bf5bce1b4a6d4ea8a5bba1492211229c5f86791a244810ef1a623450c5987786a29c1c362dd50d262b8258ad23b221e31dc10d286a1021623489d16ee0ad25d49c9915f4e5)
(k 9 17 0xf750c3267d95f4fc709aa4e464c4bc7b8b88d552d6931a1613747ba7e1ee9cb0a0699373dd690953247444e48b87fa961fe9b90f3c43c4b8b4a29651c46d43324ed5d4584b48cd09c9da5c5751babe84e49f8d097537a7698a1471ee2cd6915f2469f90f3556d0afb86386a59470f706cccbafe7d90f2be3dd3f05b8e11ee17ee2afea39aa4dc5fca383dd3721e6aaea16f2541a60fa714baade7d85f975146634f73547682da59caf9aa2fcfb1da3fc7b8ef4fd6b0c513f03850f33e4293f2fec28c537539574704788bb8b49a50bf3bcafa7e59c6954746c9b85a51b1ba2dd6b04dcaf9321861a4629e26399f34a23539028d372be67d3925e43c2954b2865a5752fa644e516b2d26843264fdd52d63a262c60aba2c2b78bb9d92bab489f9a1272384b4b0a4a8e49613225a5b51a51921ee3bc2b4e130ab48778e122630cb0ade17d695392946949c87785f8568bf34c684149de8d84896e18e5ac6ecd313aa1ad21693bc57c618a31b644d390cf46c6982b5772fe70c46c9d50cf13953d)
)
)
(br 173
(k 9 21 0x7e96928e4f42fd4b13d4bc0db5049c95f25e5bcc70b695f1aa2fcdb1ba4f43f49e9ca9fa161394bca594744c8d8a08e51e23546e87e96d30a494c487eabe1312be45d69306574b892f52c0c18e66248697d1712fa574b4b4a7e98a1fa61ca530a18727e5a467d5d3f4d55044c4729251829e8226cd9b33060fd61460d2559cb7aba1c931cc99871ba7047852534ab69754e4db43c5f42161253d1aa8785d46091b57428c6091b1869e93522e7889190f44c4949c89a9e26d846d5d21a6e84fc2da9f9754bc608574bf9752ee628a54e50f0bda8251d1326a7699e1610b30c70fe789373944288d34a06d34278a6aae82ee39456b4278aea0cf3c4469755b42965c49c975434729690549ca3853d0bf1694f4851755b52f13f28e52cba8a5ad25f42a4708f11869e862ada8d85893907a1c25a4688db214508c949413336c768d12969a8cd21a04692aae97d2da6e925304ff15d21630abb83351b57cba804d9b65c4be97728cc99693f4c51c219336cd530a46d411ca24a9e83f4ab13927a3c4629351aa3946ea169b8246ae8af29689a8e6981fe6eaba3949a96d10f26e5fc50aea2ee60c9e8ba869a7a9b82fd4727e43d4b2fa312b4a4a19e2ee9b85eca597e5b467a8e4fca30729ba2344fca35844e430ac4857d692c25d4851c29e8e51ba27e5bcbaada2ea5bca394b4941ba5d56d30a39492932978c18728d11a69e89c9472d2ba85d4ed5b430687a4a17d17e60d4730e4e45a52f27e51a362c246c9e86390f1fe4349513921eba80d243d3d26c6890d294192bd96d14734d2514b2729a98228228209d15e2945089930c30ca31a6a39872fc2fca3a7e2ea2fc5f4a09754bd370142398a330c9b97e4b89793f1a630cc73f4eb)
(br 165
(br 174
(k 8 18 0x13e3b57530a1c9324b4824636ce29416a4b08bfae25a49569473436d415d436c768e1382694bf83697f182648609a118646a6a0ef1245fc5f96713f28e919a736c4dc9191711759c559a66288b8bd9de35259cd31231b62f664d47102b49ca7e830d0f27e4dc6986156936c2fc2fc699935a4a09ee35230636c53a1e48c579130b498b352919133dd7f0fd1f60e518a878d326e3dcf134aba851d170bf36c28eb49ee4fd6135430661872a8e0853465f84c4a0b0659d0f15e6d8b49a50a32d25dce12be7f85dc36d412c2c182758328cef027c5f9fa17eb4a2e15f5a4bb9de69a361875dc3257531605f97f51ceb1a636c77864c61aee48caf9870c934abd91ad483ac7b8ef5dcd09c35a525)
(k 9 20 0x22e5dcd391b644978c1afe3660e530c6090d3fc57cd30bfb627bace0e55dc6a5675bc3dc6d874439537644788d99131a6be86d9929a8e8869aee3ac6c43bc768d51a645c7faee0fd644eb4d41f6bb87e9d664abeba83a28789a942c8836d355f412a6a9e232531036d2515aaf91b1a10c11251d661da157c988759316c57515f5bc4949f9312863ad914f43a21673ecc197f6c410a244f1685350c90778e11cabe8d357c5091b4f416f36c7b8f11ca34d7d1ba9cb0a0d31ed2fe2621b67d8ed1d65fcfd57c3dcd55d45fcb39394349e845c878f73f45fd7530abea820f14d409736d0f26eba8879ee077933246bfa8e4fc8781925050f16f3dc9f9b63b5673f43bc3fd6727ea192f5c41b645c7f8f74bc5c4fd1ca3425c4a3836ca39aa7b8eb0c3192362644d09a336c2be78c9534c324eb08bb4251c2c4db354fd08139575013e66b6a3ac709852ea11234c3ecf08d31de36cf4962728284589b63ac1b4e5314fd1babe88b8d2aee3941de3dd750d3394a095a14630c698708e51a6bb887a821c236d4746c0d2aeea194a5d4c29829e81431de5bd7733665ceb32428628cef07799243d2f3446ccbe91b1b34bc878deb3624ce50fd1de2ee729a13ec698d51433dc2fc3144d94308d2fa7b9d63f4728d348c59cd18d336c21e4bcdb07daee2ee618db32e68c65d333bc69abe92ad219a3ac4bc9ca823ae5a41dc51969614fd18535430ab49ca23457cc5857c4fa2e2d2759370a32d205930ce51931ca28cb498a778779ee7e92f5f46e8b48c925e44c7f8eb1da28230619dd713f28cb492f61446836d171a518a7f8f70ed2be97864aeabea1a17d0c1272869d5694336b497d282295750eb2d250ce54f561)
)
(br 163
(k 9 20 0x758fb2f6374a093d32615f4d45d46e86a9352eaaf89197b5f4d2ada1a157cf69bd34a4c57115f4f45c46e9a10db98635575236b5ade17b57c19a1d6c8abe6957526e1670db1da6687b9aa7b4ed9a55d4869935053306a8c50c5504694695251aaafada4f53f15f1d527a64d411a93126843f5371ba48d6f03ac6a89950472aea9986a99127a9fac21893863aade97b3821ee4f5a97844f4624c9ade2eeb084d4eb1aab8a6e24a4d4ba85dd3f36e3dda10684ba8bf3ac2cce14942fc3dda13f41fabaac29b9920e99f6c48778cd5c45c4c96940e13dc5fcdb27ac49c10c907b9d64fc3246d85313f19251b429293566c3ac1771a6678e14941d63047b9a67eb1219b64d750fd6a53728434a6a91b051aee2f6b5a6e6e8d088d9fa67c6e8d099f2da6a46957f1a75d4b89d65ec9fabe18a1a51a5192bf8d6ade2f6bb99331660ceb1b6285251832de1a917e7b8b68c936d251bad087e9832ce374e51a138234a6e9aa16d34ac587e8eb5dc3dd83585230778db0ef1da9f9fa1da8d8d089e9613428d8fd5d407793f326399b626e45c779a659cfd09b8ab2f65b9ba274c503f4698baaf6448274518d33ec3e9627b834cbd9ee6e8694599a617e5fc6e8893dce13554157438475832668cdb67c698e13f4669310d9897694362778699ee6699306946699326e6a9ee26e64ceb435751a50589a6c9864c778e667c326cf92ebe8853946e84b8cd0e125e2eeea9c16940c9294eb19e3345dcd32146d83047b97b1bb19275baa36c52aea25e1462b44b8db3ec3bc569a60856949b97e72a7a3661faec84f4bb96746c1f6b38db3f4e50c49fa46cbf9671b6628bd85ecbf91b19eb39f60d9b12b0869ace5fcf71b66a8b59bb346de859c698eb5ecc996b1933865ad7f1a3584312d2982cfaba14325e5bd0d0b11b7324fd0e116f3dc6688d87b8db5fd5d09f9b634c2fc4e9ee7e9aa322794668c56943f5755b569)
(br 174
(br 160
(k 8 15 0x57cb49c20b89893669fafe5acdb077b3e2d66d9133b44dc4b95f4f410b0c8ed06eb0644d1b1672f65fc9f9e54e49eb0a17727eb09c92d2da81ee224d35dc45c9b8f71f65fcb303b26d97f57cfd4c43bc57d1b0778eb4dcb3a7242aea1674dc1671e2878ef28c384b713f375392d607719e3755f0519da2fd3f46c1674fc779172be5acdb0ef13f2466d9da0572dc698c71b64fcc99d67e98a16b4fcaf8d31230b3a7e3428788d0c27d8991a636cf109893f57c8b89b2d67e85b89d11a16e2745597e2642dca70c38894dc8b93f26c136ba9e21f629c4d87d2c4f7019eb58d659c6d8d33dc1ee25c8d2da449ba1f63dc18e2dcf70f712669ace11b1ba69abe0cf97f6dc164af3dd6b384d5)
(k 9 19 0x22e1e20bbba27895f22ed2b524a8d28624b491721ed292a8d88795f0cf8a133c2dceb62443c2ee5f96f386312cf9de17e7b8eb5a40c95acfb06987d2346d8e157da949459cfb8929bb34c878f397e19e789ca1e2284142b59256857505f9ca325610d299731a1eebb8634f75ac6dd671c92de2deb38b3ad6e19660eb24a5fcb090b2fc3f4b690b2c2d4859c354b0a16638b69a533c7f8b48f11ba7bad60b3b863ad8b0d4ace67cb4ad6af8c586da4a584c6ae2918694bbad22d2b68b4b1a342c38b5ade70c6ec69cddb42386b5abe3aa615c91a70e4ad67b98d37ec48668dd585a31772de1851fab591b3d2c69b313d66ccb85dd871671facd9c36841da36d235844942d6cf8f73557164d3f19f1b619abb95f0dd5c40e4648b48eb2146857505fad260ce54f5311850c50c7394fd05aca33342d6b49ca2d266cf71d6928b08fd1ba1ca374cf9f61fa878c99233dcd50788851ee698cf1da31657c6fc685c35a41d667895142385890a15dc1a1384b391a3243aca117b34ccf97e3122dee6834cbb87d3bc5f8e1325a94942d657da134a3c57503ac7091a5d4951cab0a7a9b834c688a10bbb2664a4a9a83265bc69a6e57ceb15f384614d286855f394f10699a10fa43c2de34d373ad2509b9d6694f71253847891a18d32e61cb32da5bcd18728a10c53c46e8b68c521691842d232fd77068d772ced096d3666a55f4fd39)
)
(k 9 21 0xc95d4c49de44c1922ee469de3945dce14946a4bb9311d61e2324be8eb0eb6443c5b15d4c4a5e0ef304528b72ea3956104a8c71a6779170ba9de1ca34cb758433c17e778fb1fe61867d6b1ca2dcd318736d2510f1d66cd2f5a418e3acbf21e1d6508ea8e507799ebe9e21a6468d08f16346858905b97e235614e4312b49931692463ad0d1690fd3556d27a0fb21e4bc7fba63ac85877ac20ff1f68685b4ff16d36cc28b488d1aab8a4a9980db5a4509fac29710d51dab69390b117e36cb89394952357d3f0b4a6e59c3b2322322e49b70c35a4db0972ee5a47d9a6af85a4d2abe4dceb0bba660618d33bd772fe25e6d8eb11b2722b45b99eaf96b07ea1eb39daba8b0836c9f8f49393ad5f1a52c25d4585a13b4c55b45a49f85a4db57cd51d53746141393dd8559c5a56b25e1aa2cc759234fc4bc7e87d93f3549c9a513f2d212e334d563435497b0aafa1a30a694b486c5a52eab091b4f541068a7a3347096d21a34ab58c38bb9de266858eb06da2e324f709e92eb3864a5ea086bc7295e3dc2d6b4b3e0bbaea4a8c51da394ef10d5bcd3028c4c9ee314758ff0d563475dc5434729ba1fe4fc6a8504f718a45c7fada9186685093510a33492a660e1b523356f16d4e45bd7524a16b6a46692567cb48ad31c1ca7d84a8b12ea49466a6667cc30fb0ae234b7064b522845d4b73ac5b4b08dd46c34c608a51691d55d43aabaa729e8698cd1da728c51331915bcc18649f65fc7290b9e75a4fd0d08491da628cd5b45b434c67cb7992b487083f56f23664aee928b7864aea0eb5d53927a2deb8a6a778435a52ea3944f44d4d28dd5b45dd750e11e2395691693bc85b0e16d2d23fd0d18a394262c896934a505750c14d533040969262baa368b82ecef1753ec7889885a46e9767dade27a3f4729753ad2f0b483ec91b0e624db1a23543ece518b1fe3ec6aae24e5251da6340c3992778f11ca15a7f8eb5a53d0eb4353f57d43)
)
)
)
)
)
)
(br 234
(br 192
(br 146
(br 109
(k 9 19 0x4e4ac93d0ada664fd710fb24643cc3057d63286429a32969789e93942cc4819eafa6a13f2b6af8af8fb62451cafb36b68a599b10f57c59c778f74d41d657c7bb366fcc49ad51d5d057d475749790d167316d6ab23369e8c299d14b2be6f4ce8a5624294deaea4e49e827ac38c70cf27eaf8da3dca3b5a386d083ed5f1ee5d55973451c2ba7d8b9382af8d69bd3464f4ad97956451caf816c598da51dad175565cd82412aae8cd9232be5b4ada7e4bc4fd3319b15b2baaf92353c48caf85750c15f5b5472c656d750afa8e58c48d4f4d443cad8afa9e9c8b195b4f5f51350c11d6684c295b5649e89f95f1f66156d694a10b39a727aac8858c360ccd87290d1faaf89f83ec9195f13a5e59d0cd12ad68c2b4aac848d5f09d56535091a8e58ccd89f90d57d6d27a5d4a16445c4c295f1832be29e6f4d2b361363dd894fc53d2f2b21ee10d57c6cd633ec30cd350c56ca18ef27e1f6b38adab29e89798927e60c3bc7b897943362af98965c48d6752d69)
(br 112
(k 9 16 0x52d9104bd59644eb08d93f6f4d29cd3947d8a587d82fda34fc4bceb69469a7a29415f34cae9a30d4528574ac8da228950aeaf2564b68758ff051cbf162368831dd231372965982b2638da334a57041471b451df50ef0ae4fc595749c850ca3a46b681b4bb9d62cd590668570ba1a412aba5649528c2ba4fc0daac9431ec4a8a19fa3062ee2cd5926aa5946059aba59ca588f51caf9a60b32462493f2ec5749a8892a4fb075ac659cbb8ff27e42c2b25f9f628e698aea969e9421d615d2da75866966a38314519d619a28cb33fc3dc118af97e6a5230b356464c2eeac89e8ceab2625470e686128cff3ac6a4758b317e15f2bafaa8e9f85f81fc3097e758d321617e34d0f1fe918da0cd2963bda503ed677855d1232beb682bd774f43349e8593067f8574b6af667c7e8ad51c4dc7785d86a34a8785f8c8be229ed18f632256ab24487841b4428cd12a2caba2f65dc9ca7a6946b42cef8bc26745dc9b8eb166e6ab2d091a066a8e53d6d27a2ee30c1b452a5e1fd5905d27a1fc7fa722461761893d1945649504286d11a29ceb12f1fe598979472961391aca59471869189a92328e3fcb370c0bac294a2c830d8510a1b4528721fe29c1fe978b38af9235b58728434c851242dc2992f14748c57c9a94a5481acdeab24d4b69470f72729f93d2c4b5)
(k 9 21 0x14f5a53728e14a53c5f9474fc8d833653d8b32e51c74d7728c142ae952a595f13730a584af92f2d258c674b48a312312f17e26497146b18ceb3e7f87fa362c65a421c588995645a55f43c43d0b15f089286b49de39a2ec51891a7e26a2a429c52cbf28c564ad95f34e4d8b343c16687a3642c14630d4b0a32fca795f3bccf0b50f8ad21142e9120e4224ad07e9124e8410b227a5c8611326382d2ac9350520c4e691a1a44c9a51722a4c53942a4234a18519522dc5c9fe19e43c61a16162638a397514a11e5a415d2be15d3f29e7f8e18a91125b8ae93351cac91a33a14b51d5d272564529752853705199e10a4486506793f28c8591b284bf0acaee2eea595f14f42d0f3bc7e8b533426e8791b10b3eca38564c114b26e51ccf3bcd302853717ea78fb0fb5dca59ee13725ea585a89956451cbb937584ad8b917717228d6910d2f248cc58bbaba4d49c89a89b316284978ef132ac8584b1977624779a12460a35dc7bab22ee9aa9618b284316ae96152c74cc59f632e2dd2351c0d23169bb2628c4bd631632fc51cac97148c5a50d53c4342ba5090d624b48b4adaad99e16326c5e4ba96328427ebb9473ec5a83bc42a6e2d56916329e918bba1e6084e49904e4ae8f65d45ba6e43c58c1882ea9b89258ca352c52c3d952508e504b942395693141fa448610da26428e4dca12d248cad99e6383ec326ada9646c4dc5e49baf6296ad986a396930e43c5b80b715e468bf565370bf3dc8799727261cbd94b28605d451af253ca117e7355d51d2334ceb)
)
)
(br 126
(k 9 24 0x1475749989a8a99350baa96a3942142bea621472faba9820de1795749c9615dc60a2e07752c2a62348756c6099209aabaa797527250ca58d2a8e14318a0ca1b4fb3bc266142afaa69b89988334e48cbf07b14726e5fa9605dd5d2c246cdfa8e5f946648d39431435dc2f25f8af51c5f45a98e6192f3ac8582ba64aee2a65848b94329e608a19120ae992a382e4c892316664aa617e51ca9a960cd97e234a99633253725e53ceb3dc2ea5f92f14716a5d49c8ad8a315d51c6194f13505f966ae9852ea58d1752c19277aa61864e43bcd394311e2dc63aa6af833a5d4a193e508b317e918ae9912ea28e5b459a2e8d816ea395f2fceb0b39533225d53515b2a69ca1e699da16d21eba9a505e54b2864dc2945099154c5caea1465b5a53bc0a13245b893172ba8a53dc8599a1a50a7a6e57ca5ac2c28724a5209362d294b272be8684266b3b22174b18af962bca6a1437d4a994737a2cc54d855b430a4282e9421d44a8d0b9a44abe88d574e116d30a5c45c5350fa9633ecb381471d6e9b4253c54d31314faaba434c6857cbca8e2c67154315315357c758fb3156d14a2be9c8ba8bcaba52c9cb0a4d4674ae8b695f1f66289514af09a52845b457cd394b5d469d613061675d42855f4d5910c994b584af95b16d087ada575c10294a9052878a10ef22e43cd328c7d98a19743c9795f5d459ca7826aba29eafa6a17534e6199b2da1f64d49d135695470528b1314645352be9cafa0a31f66b5471ee59c878ae84cd8726aaf8d3b2e26ab382ce9a94b43cf718e50c3ec918c726aa3aa626a50d0b25e649b6057c3bd53286c8aea3296334a234be8c8857c69a8e2e43ac9b9171470a545c449dea5afa634c2ac20c8ac65dcb39611370d318a8b8ef52d7d19161539077aea10f5d4b54c4e5)
(br 154
(k 8 17 0x1e21fe3057722eac9752da30e42c8bace1a11d65dcd31c21f6b38788993366dabe1a63dc0759de3fc3acf7675771c553d591753123dc7d8619d31ee384ff59c19f266778ff6745690d57d4b0a7a9634cc395f192b18768ff1de132758ac8eb1da7286ecbc9af59ca194f2da58ca58a194f2b264467867a96778b399d2da7d4e128434cac96d0ac96d644eb0c8b3a7291a21a63453d6d16d3847296a070559296fe8ca17710f22e3dc7291aacb3a2b2b190d69410ec88728e159c6ec858ab53cb69635f539)
(br 174
(k 7 17 0x788744bb89952c5dd4f2a66e8b493f078b3a375772a69e8a5ac21671a41a5833921044fc990b1a9651c59c614d69a13a2ce9c532433c648491422b4f11c138a6d57d06d90a26458cbb8c33fc30ad399e0d23244ca2e1892c270865d772be714b099228411c639329f87f8db3461da58d4b53ca98e2a621c22642ee59c7f3da584c951cdd46cc50af83fcf152c59d7d0a3b2e14b5dc61d533bc66d6d4f51b1d130575)
(br 114
(k 8 17 0x16a3c41ba9f96921654c14734cd38b759ca99630fe8ad1e2b483fc8b9675f4c1ab658ca9b62376694274708590521c234cad9596ecd2ad21de19a34c61ab64fcc1877ab259cf167419e56c8b9672f63fcc315b1babb9535851b03c4c89a62dc78c439612a677a36ba84c833c56ad25d4ac9612a64dc7d9de2b654cb09752c65480b91757d10f3fc43cdb16aada160a9584ce8ad2d270a5e07f8ef3ec6994b5849799b16751c3fc2b5470e15845cad20c89123c56956435216abaaee4bd630f111ea9a861de3ac708cd1b619e10b1c27f86b16e9b96a26e59cd30b096752cad99b2a66e8675b32f669434c6d8eb1fe3bcb1a964bd7d4e53d)
(k 9 19 0x2be14f64453cf127e0cf3c45098a6951b1472bece8a390f25e29651c1dea5a5e19e51d5f56460aea29657c53ca985c93f57c91ada635431a500d4cf18e4c8a91125a8ac82cc734d4bca268891892beb6887989254b55d539059c608c33fd4316e54ca58cf21e18752d2f02e4678b54e50f2963242fa448a934c34d4324644c7f9da12f1a6a783eda52ea5b54321e15943d392967b89f83125f4aca6e2b68799e2966d93f05288516a678db2dd39034c9f95b694695854e4734beaea60836c7ba9e4fc7fa86758c29592a634a33a2144fd610ceab266c7fad2c28599535b52f06498aa19c2868599670c390a2624fdbb2c66944fd9d028c8526436cb395f22e54a726281d63fd4f2c65195350c4fd8513f31254c29eb69612a60c259c16a6b56d29659d7d2c254ca31372a644a722721942be6949cac22d48512a60860ca995f2ce1fe2ce9f9173156d50d0d3743c44fc33d2f3045f5b11431af4bc60cbb8dd1c25f5690369c23744c8c14fca5ac210f2a68d85a97d4e41a6ad846d1726e3dc87a9658d9716e0bba364e4cd89ba5e60d5b28e25e584d499154cef097a1e58d0b0ff1e259ca587dac6a1866d5328eb6aea060aee62cbdab252c0d31d6bbb3a7b4d886da721b697ab625e0a19836c45ed2f51c46d5b2b25dcc10ac94351c34c9baeecead22ee27e51d3709baeeb48758e10caac94b5842b251c21519e75a7e58c76a5e608609630cd56ca5b6225e3ec4d8a911219e0a424982147264be88b9822a4dd09fa5e2cc6e969385610509d61370d6759a61fe2dca196d2c25f4dd0b0a96564e14e4b569421e2859d11b12f54d751c15ec46d6d26e2eeb3897ac65a43ac77866d37322a9a724fc2ce6790f1de2ce1d63fc694d7b429caee3222a643d1b5d4b4a962f63bc699931677b44fc9b96719b5a59d0c30eb5dc5a97b1772f63bd914e5596153d)
)
)
)
)
)
(br 146
(br 100
(k 8 24 0x64ca394b0bd98530e1472fc7f9770d0b0e7db063425c5750b89a160d0f2b60d0af661dad2ea9baba3069a92f1d917b684ba8d0b0a6453d2861754d443c1465f8c19dea38bc92333d5d25ea58322c9877b16614c1904aea6954b23618348cc9864cbaaee9b8d293552d5d56417e3a665d2f19ea596d2e21de52c9e8bb9231fea1ab256d693ac52ca18c181ccbd8c757cb4a7e27aac84f8cf52c2becfa865d8a190f42ccd0932860a51ac4395e27e25cac891a8627e3bc2eeb4a5ea582eea593d4bc8793f1ec2b64d49e9911355d4bda965b5473acd108d94b19ea390f03044993e33d5f04f8299d6ae8cf51cef216698d38c707eaba5645756d18b66d471a743c27a4d4a19472967d91b59c57cac9470b4ab2a5a5e2ce5a47794342cdb08513704a88d3ac25430966a3823466b429eaba0cd5dcaf9a51a1575591f55b4e1)
(br 80
(k 9 19 0x57c33eb38baa960bc96d25e30bae9fa1e169266305591592865294705196943c62c65d6952cac8c3a8651cdb0ac94a639de15f32ea596d27e91877a162b22fc6d9fe14727a60d5d26650cb48a3ab210f27e4cc7357c5d4b395f2b25a54b0c12a4fb09f9871671de4fd5d21e2ea322b395952c59cc3ad26d9ee2b23fc9793f14b1f6a395f12f0e99972ea9783ed5926a574d98c35dd4b15d4fc56452c7daee5b5472be7795b33c19e7d8ad9892b287867ca5861a86af90f1872f65b5473bc31614b33d6713d43cdb3dcd30bcaba4f451cbaab22b6b685e4b68c3574aca462b661d690c590f5649f84dc5b523575471771771829b96956c26e4fccbad218632651aee2b25dd5b1752654b33c0c999f5e4baaba5b45d55951c879a67587d89c94b57c2cd470744bf5dcaf9a50bcaee4dce6b421773263adf538a67cde82c85d123334e6b42a39c91cd70428e4dcbb9d6c4861c51de12fcaf98b4f49caba1a5704d09932f203359f34aa591b5dc2095dc9bb26c187d92357d912ceac83c2aea4643c48d5f5b4e1)
(k 9 18 0x18e4dc87abe26628d3f0afa6eac86889b99e31629cdb52ca18af93f296039b6e62caeabe564a59b67d827a62cac9deaf96726e69857465cb395952cc39b67b86253f25e296564bb8b70d99773ec69a867b9aa082334ad9892b22ee56425eaf9596941431de26ab2c983bccf1a63ed4b0ba214910d30ff14e296c486a09a488591b41fc858ef2b22146444992309bab26249715931242922148778db94b2ce65c6ed750ef0522fd773ca10f334a58a71dec5abe19b316af9672ee3bca1ab2449ca31239a0ce4dc50d230930d21fccf5dd4b2e22965c55b0d9a6e26e13721ec59de644998b72dabb93d0d125ea195b564eb0bb8bca8e4dd5d26a0d2a8eae969564a18b49592f2a5834444ad22ba5a4c10c134c05f986bba9657c316a599f3266999e7785fa362868586786789fad25653718a344559fe1062964fc15c6788b17e28d5d354af8c318a14b51c33e679933bcd33ec7e8574b493d1865650f28e21e4bcad96952c52cb69432b216d2fd4748c574c98a31934e49f84dc91abaa386183bd8b18ab48ae9595e54b1770a31825dd3717ead99e067d7b0ae56d5d30e4cc5ecc39a73224f4aca96a390f34ceb02f291aee3bc3ea6857951c28e6854b2f25ed3727207597b4dc28e685a952d773069e815d77166b3aba246644c4abe34a036b22bb9a552c9c85f9a55742ecbcabe59d590758faa46a39395b4e1048d5f52c57d4727e3b210454891342ad876443cd09337740eb224ecb3e43cbf2b6bb851c77a966957956425ea588d8d293762d5f0ef0629d63bd4b286bb843d77062bba1232445892f2bec58afb229b943565693948d)
)
)
(br 154
(k 9 16 0x5d466cba8db3243ec8d3120f71b6685795f54b06d8ed1c20d35dc759921924681d629579262ddafa69d4b26eaf8648ed062c98a8e43d4b57d71034c768db19277864a6e1791465088d1928ba96ad83ca58975284d28850ef2355d0cfb22322b39a134a21e6ccbd9661c23c6af8709422ce6848d5e421c59b1219e322685672f2ba833e634bf21a17e2665989994b2eac59e22963dc998e128577037643abe2ccc19936456d06d8d319e7882f91a3226bccdb2632262d9f59d5905f8d0b06b396d34aae8296479e2296778a59421e269872a461e22fc30cba9ca33c638d31b65ec69ceb57c1cad98af0f152cc9aceada7212328e574f7010ed08f72622689b8552444c48552cf13540ef35e69aee30667d670f11b634d5f0b38778fb2846dabe0ff5dc5c4c197757cc3836d5f59cf14ccbd80a3294ba9de4cc758f708d1427faee1792b2918971b6262192ba93d075aeeac9de2ee30cbc9feaf98907b8ff5dd711a91b66445dd9f3123665dc698330ce7b8fb0db3fd6752d43)
(br 158
(k 9 16 0xa191b16415abb91b30e59caf9e2d0a09077a3650cb098b1122be50cb0b42c886994b3a650c50c649e22bed98db3163ac3bcaf874c649373bc50ceb5dda15a41d634db1412804ec857ca19673b4224cd0eb325770afb429899f50405b8ed1c2bb9c54e5a90648e157c1a61823ad371921127091a2f63dd415dd6130605f939764ee93718256d775643164bca1abe63451c326648d11a6385611821c28d9435dc10a304a1aeeacad21b62d242c3446da7246c57cb39434bc2b66d8af90a575833c486409a6d8aa508334ef0d33b421e60cb3b666da822d2735f91921b611b34c0cc269b6648d11da1caea4a82b25f55b2beb48ac9412d219e4fca58a59a636c789590f159cb490a8d843d4b2d259c32442a5eba8b48b490a608214f10ef564565a52965f5396145d4a59590bb1d615a15b3bac88c89dd2162e92e0e6d284bc8d99e0526d9a52143843bd4352c910ff1660f628e564c30970e11a6338cf5dd1b2242b64fd5928e3161a633d7752c3ecd98c32163ae7095f4bc2fa57ddd5d4b15a436244a721b17740995f4c29135ecc99674e415aaf9935a49f81395dcbeb2660cef21e26c69ab20da28cb3a96077aee60d5b2b259c69a362d260c166bb983565433c4e5)
(br 114
(k 5 12 0xa590f26e0a5132ee8c54e4f10c98614bf1de2354b1172be1bb57cef25e9c97517756d7d3f46e969)
(br 126
(k 9 24 0x574d09a512f051c9b95f2963d97e10a264af96e2be979d60bf29636c979d677852c9b8f62dc979da14b09242851c552da4c9a6628759771d15d48594a2c25c45ec893b23ec1545890f1231de57ca581525faba52cc918e758e496d0ada1e488a93b41f667d8316719727e57c5b8c9acec1ada16725e45cdb95f4e4a59a56242daae96161cdb31402bc5fab6c18cda8eae93f2beb69890aea2e4fd6115d132b885dd612460af1364fd6d2ce2f64fd37574f702da7b90f0a759c7d98348d5d15d57c5dd6115d2ccc49c26a86d84c4248590c238444a666a9394345843846d9aa50c2c2449a11d6afb1a29457c584b68b69b3342b395f36c6ccb69ee2c250c1196d0db4c4ef05192f2965b4c52be75859c9795f36c759f62ce57ccf96d26219f6ec9b83ec45146bb9ee6aaeaa080db1da3ad5f0ef585415d41b63dcd55b59107087dbb21a64fc9b982ae8a395d06dace4c419a98abea0aea04992352c27eb386136c3a2d29c2ae9312eac284b869c9caba296ba817eb399f28eae8ae97952c62cbc95f4e523059cbca96aeb0a3125040d21ec4db3e62ca34fcdb036c918fb192a39392824dc36d3f5743241b55b5b434c548bb57ceb03246d12a1b62dca38a08da1a4a3382ae8c49d1614b69da62851ca58fb5d43ac7696719aa094a50818736c62a66b095f0698a50c54cd4156c67c67c7698a3dc3bc3bd7722e1a536d0f56c59cc595f08bb26cfac24c54b0af8c35858514b14b58452c3bc296724911130cac2a0aea18a614087b3e6d98a3dd672da14a3ad5f4e57d034d471122dc304eb0613845048b844a8e27e59ca081a11c2a0af65e5234dcf735442aba5f48d)
(br 174
(k 9 19 0x5a54714b1692962496110a3125dd3f46c9b86253f0bb89543cb096908933657d3f13f19ea0a36c28c58db22628eb08bb95f6149887b9474dcc11410db1862ce57cbb9fe33c8b87b0691a112a036892468950c4c91422ce0d4b0952a3822cad8c9142a3961504234a09610fb284348f14fd1b0bf1fe4c98a27e504c194b0cf93f51ca59b614659c30ed28b716d34c5dcc3ad2a393716934aa5851cc19362dd413dc1774dc591f660c8b8448911ba234b48b48913ed47028eb3a2e3ecd31eea59c2067a8e4fc8913f30411a8789f9772be679171a6788618bf28234c8b8b72b231c34d473846da366a8504bb8f134c6d8b48c122623485ac2668c18879375ec21459c54ab62c259c4da7ec2836d3f26e26e46cf1152384c54e4684b68db12225444819e62a960c5685412da78aea0bb9baa593128256431234c64abe19236c678912be9f8679e23121a67dd773065654b0c291319e3257736652cb68db504c50a30bbb12a597126229657d471130d319a778db504f692a2ee60ca09790c4a1e57c249170db2a470860c91152a095931416728c2c92a1844c8ad3c5390fa86299228d4b0a92daa0845c8798a2b44c81a69b9b3684b6a829caea304ed)
(k 9 15 0x2ee6cd5f5a49c97936a1d93142be9cbea3dc5641fea19d63dd6915f2ee1b6429d1152c883ed2f18a64856c69aee3665e45e59f352af8afa8621e57c57cbc897a864dcf10a307798a57d2f075a96a1992ac83bc7589788f236794cf57d413b575025eaf8d33c54b0cf25e59d411f727e16736c282b48b4ab27093f4bc60859d412b29ca1ac28a3830aa08bba7e52d612ea286a39593dc4bc3ed8d22643ce111a6a8d28b485a5a557cc1939282b0845c2ee57d9f1412bec4a7eb087b867d614bd4b0584f7505391895a5853740c559ca0a72564ad8384c5a8e564067cac94662a966da5e3043b47595f0c5565390ed2723acb0aea86826429446ad2978c10552be9c9babe8a18afa82564e49790b71824bd0d19218751c60caf9670ff5a5430b09ba3453f010e2e8aa214549ba3852f0a1192ba8a093f4e41a946d5b2ea1ba3c4d29754e4a184e49f89f99e6e8d4aeaaf9593b4c512f21e2ee4bc5ed3f08d1a519ab4a8e2d2ac9ee1763044c826669da510e5a5612ce7b9ba21e51ce13556d)
)
)
)
)
)
)
)
(br 241
(br 192
(br 146
(br 109
(k 9 19 0x27eae8ac9636941672cc8596b26aae94f16b58c13327eb695953c9e8cbab6d28b38971632ceac83dcb93864d4acabaf0a1e2d66944e466c5890b53d0f34c694ac8a715d2c29f8b08b19832b253ca13dc34a50a5e0d095966d7913a2c256da51a32b6faa8e066b3a9628e4fc7b959027e3dc7b1621d661abaa38d69c52ba51d592852319b2b250c4fd630b6a8e4e45c53f48c51cd303069faba5097114f5642855b43c5fc58cba9424bc694b0a8ea5b9a2b25d4b193d09797f21e7b93516160c1a6758cf2eaa396752c52ca19473ec0f752ccb94f564a3a46c883264d8c51722c6758868b12166983ad0d284136609561a65acb397e32658d2353cad832634d632c256458d6713ad38a71673dc77a962969e856c69a665d4aeb2e1ee3bc19e5756b2ce64cd30ff34a33cfb15d48c3dc699232cd470de95b52d2f5f42b25ac9795b4f434c85a6629e3fc97a8607597ec482fceb314b68fb28648d3f09f9832fe59cf752d69)
(br 119
(k 8 18 0x2a4eb27e42c1d6c193316e15e1d62bd333ec1f6469462ee13f35e1ec589770d4d091abc81b49994624ca107f8933ac3695916215d2f221c9f9460f4a10690921ed7d0559c91b45094a629c20468ad1c23695e1fc1fc5da1e1592242a44c9f6146878548a32fc087124a3384eb14a618c1021e61943225771624fc2fc0f4a527e708618e13ac23c5194263818642cc99822f60c730d6f5dc15d2ecff16e9fa6e1372666194f16e42c9e95d2be4fd0f07b1362b20a151cc114a61a966684dc36e7587d98ea3aba26e51d3f0eb2de70d4f1371470c33accfaba5bd4b2be6785753716f2f62f6a585eca328675a8e1a707e6146d57c2d6a385bd472d6a78a3a9633e52d5f33cd3)
(br 117
(k 9 19 0x538bf1461372fc8785e46511a518992a42ba564a34d44bd430a925e7e85c4beab651ca79631f648c26e21d930ff28e5196309b8f710ec98a384caba56cc30575472e25853721e518a5ac654b122b6246a7862d2351d6d13716313717e9faba53ca38d08a31ee6fd232dc15d33abb96f52ca389b963296a7a6a67851ca11f648c878a794725e5b87d92f2d243d6d0b512313e4d90f4d4c10fb29643c518978b723425e67852c9c99e4693212f33c590a79fe139234cf1a41ec7e95219e2556915d29e5b451cfb03f9631ec1636244928e51a964bc4bd69284c50c50d64f45c92f0c312e20c978b70f628e7d85096a48ccf17e6382b27f92f12f43c8d06d0f65082da624bba6610e9190a26e51c7ea5e2b253c4dd4714714a3fd2f0c1a8e5dc9f246518c1a3615d51c5dc7f92f27e9b8b1a1e48cb70509462ee99867ccda6e43ca597729e4fd2313327c7b2fc0c508b12a284bf13ea390f1634bcbb9460b7a6e52d232ee3d98619f2ba2d4618f62465b98e70852d4f21e1375bc878564ae96e2b2d699b13ea787ba9629ea1a4617967c8d89bade2fc28d4b32e19ec98a58b30b3574b796d5ec5bcbd86a4e18bf574b797b4dd4f51cd3)
(k 9 20 0x2d4574e14f4a183f86d0bb2c62e48f15943c27a51cbf46c25c878b526451ca30bc93f13650c5aa462fc42d0f31c43c2c45f90f23429e4fc369bb2c4349435a4c50b385788b2ac51d1b10f2945184ccaf2c62d4b302bc51ab29c93748cbf05094657c5a98e70842822455af643ca19662fc5b8234bf2a4194b90a3051a7e4f4a708d94756c519232fc4dcc888914226e5f91b16a5985a96e31ce1334ff1fa16715f29c99a7e564979352960a34fd47018343d772be12e979caa583955d2969e8a59632363854308d8ff25c70a8e6183852f13e3fc879762dc52c469590ba26651cb314a1c29f85c97b27eb485d9426289e89724657ca18aea8e4fcc71827d89a8b4a6e2d45f8468b71524f49a95f09318a3124d4a3246a5a1e0ada7a57c574b4a9687a3613916aad94f42ccf0971c248c678314b38ae9c2a7a166984d96328648c23cd89331bb2d47e96616a5b8b58a58fb146bb87d855a964cc9ba7e06112a518fd0fe22c668b52cc28c136a593728e57a465f89f85794725e9b8558b53422852331c4cca383161591a2c52334cf7)
)
)
)
(br 154
(k 9 16 0x54d5d4dc26c85a2e43c2a6b78a30a3aea67c4dcaca7a54ca79a677828cf121e29e27cac8b72a61a44d9a648cf7048cafa2e698b718e2a633d0f1de768a386c4b6a9e36aae93d5f458c8b95343cdb1750bf312b38b38c49b63acf726e16336d0f10f34a324768eb5c4778e29832d636a695630778f734c858778f72fa216648b736d7153c0d33bc878c91c23ad4b26eaf816cb19371c22b54b0b3ac64dc58c778db0db64c85885b12a7afa09ba966991a0eb2fcb38db3265fc384758db52cc957459cd2833664aba4c4fb06bdbf2f25fcbb99222e3dd6752c2ee7081722fcc916eae9d69b82dceb09d4c55f51c3422d4d88c97d41de7689b9d61de7285fda733e2dc779b6c88784b7a4651c778f0a6e1a15fc6856f52c3bc9babebc8784a136a1c96d4e09e53255d54cfd05dcfb22eac96d2d659c16275abe1d65dc3227b9672163fd230699de1ca7fabeb783fd772beb18758d316f1d623c2b9b627c3ac26c988eb36c568e13fc13e1fc578f134c7b8e11b60db284c145c28467da91ee45cef52d430709432f67f8f71e134a6d8eb2c63ea5fc758e111a785530a130a1ee2f2b3aea5646f45648b96736c7093a32216cba97b6942b2d297558d4b0e10c31c2304ff076af23aca799e34c2dc7e8e11828b81fa6998d5dc708a599e1a67ac5b9d677abe0ef1d62ce6d8cf6441421f46dab2d288d0ed19e5990b43c16eaf963246b688585dda932242c559a63040f7275671670eb53d6352c6a44e96334a19e34c708ef52d5f5f539)
(br 114
(k 9 19 0x286afa7251ca590f14b272be9591cd30a5a8a190f3c42f6375372fa172b490b2a617e43ca38619931d62acfb0779592a687859d9f0ef43d4b05598634cfb19418636ce11a608ba1e698b72143ec69976b48a996129656c59c69d4b2c258ca99521a6449ba10f2f654854ccf3bc699e28d85ec6505b9d6b785d46516e8788d93f1c27d8ad8b096e385690b08fb2a4588892ea42c2fcb71325a8bd8ad9533bc3bd0b3c52f12f1de2c67d93f0f12ea5ad9b0b70d32141fe569e23356905a8db1d67f8ef52d4313f1b63ac3ac779a616b4dcb38b31621664c8b72d459c699431532ce2cd37143644dd1a518b2ce3bd4b5f5394f42a63bd4b0d9b2248cb59ad0a9a5e56c6456b53ccd94b5a41e734aa393725c2c5b517610f59c9ba9606b5a546c7da8e58c1de56d4726ea5ac2be834aa393703ad2325c43c9797726ea5ad2beb3a2d2bc85a9533220ef3ac9b923216bea72296989431312fac683bcd2a964dca386954726ebe88b96a2ee2d4d0877ad648c52d471b698aea7e8374bea6e0f8b125dca9972b48f685dce6a1e2ceb48fb8bf57d3f0ad54c31266d0f2f63865ecf10eeaee59c8bad29e97d056c9f8fb1865dc6788d6244d85dccf1f6af86d9c23bd0f0709fe6ed6952c2fc788312e19d65ec71509ad259a8e8d842d9f1671f63bc9ba961f60d33ec628651de9ba8e17e36c628878c32b421e4dcc50d31347510b14736c29e36c36d4768c358d331c890d316409a614b106983d1a4ad14726e31c6991270845cd31f630cb95a41122c54722e43c6b4d082b443b5a448990fb1664c4b134c3acd093130c8d3f55d)
(br 174
(k 8 14 0x26476834c64b8a43caf87150f2c6a586f47093f674b09d12fa37a33665caf9694fca5947714192a3af66ea361470a39536d4c93ac1426990f3b411ea3917058c8dafa98851cb1142b4a9e2964c5a736cfd15f10b2da9f845dc335e33ab4a7a54c7689f953078a1ea58724a997752cdd1770b5a7ecd94b2d29ea362c63dc778cf1dabf84dc62a192a652cdd58454c6d834cd08c51b6a5b9a14b3e2af99b1ee36cb5ad203dd4b29e3b45d214508bb93710b089d1324fd6142fac987895f0bb96743d4b46c52c9196d58418e7d877a6e3065dc5ad9b2968d8eea115845ba7a1b53ca7246b55f0ef0971ee1d4eb1b6a59921b612313e1b6648ef1b5477343dc28ebf9172ee69d4b17743cafaa64c43244481235dcd6a8e1de57d53324eb19a9b8af856cbb992a39311474dd7d3f575)
(br 158
(k 9 20 0x608b482248536c768e10a45acb496119a70465020dc13ec52cef161182758e132414b2865a485624b08553741823ad6919286856cacbd20a4ee85489b94b1f6324549c233c68c23c518ca324ef1ba16b3fab48dd21a42ac208791b2866d992284768215613749903ed3f2d2b08b4a961f6684d4a86434adb1225e4fca3843ca59427b88785d95931a509d629c36c878ab19277828432a1e769820dd1fe3dcb0a6e2c636c8b8f72c2a586da1e9cb4a2d243c668550d3026d43564a58a395914358ded2b65fc17f5a4b19b656c56cef4bc3ec9b8f11a63bd6b3044bc68cc123658c4bc86ab6286a5b620e1045d1b5a4e58788db1c2b59435643bc6d8e156de914352d9d06c543236385690b4a36adb1227e384b192f0ca67434c34c649d61766e8e15a426c698ef0d3192374c1286a5ac20dd3ac8b9131de3dc698b0a9643d39694950788f7374768cf0fe9a558cb48709374fc52c7d826e4d8b3324679d62fa76982b08216428c919a28470ad21ee45cc105096716e6e932a18da84d8bb2861f65b8a91121e233cc1362758b09da1e2668d28fb2d22d26687d952174e14bc304508b702dca12867f9ba29643ced10f34c564ad94b385392d45bc3bc759770ef4dc4dca39e2ad858cfb50c17d584ef14734ca1869ac6a581a650d7734e39656dd1644e18c5a96a987b8b591b2865b4f159c43c5f4978ff3b454cc49ee312684b79632965f4b08b728675a1aba878877a6e59c644b78ab26e66c6457b1de385770d31de055304bd8ef15a17670a5e1b666c698b3bda2b470a362ce12a2d6698b75a43c4b4a7ece87f833ed29c128c5b9c23bc6da72ac89793933e5d477869ccba365bc35ab796b6c4ba8778dd4e59154c3bc0ff1ee708d31de9caee1fe3bd9b52d85)
(br 134
(k 8 19 0x27eb08fd13f1da36d2f0d09c10b96456950c304c499d5c437487a7219e31228c548c13741616948913a2542a8a11527696a35e0b55c4c4ad2565b503dc75a7e56c3dd5307fabea5ac25c49895905d8b4b3a30c638db0896c45a4c890a2be54ca5ac2708cf1612be768f74bc30c2e2215692c21ee43d5336c3225aca99ad5a4e13f456416e315593743147e90f34a6da72c289f8af9ba0fd2c2c88b09ba4fc9cb0a2ce6747e985246da83f46153925e3354f18325e3353f286d28af827c619433fcdd2263246689c94334c7d8fd0898b13229c9531fa50ceb2d56d07ea9e4dca584bd9d2d60c4a9e4bcad977295612da0dd19e529ad4e5a50a584936c752b218252c7e96b25e4dc366758ed4e4ac96a14b0629b6989fa5b429476a5e565b55f45fca982dcd321e7685b49895943d2f22616a5f4cf26e3fc50c3fc8796752cfb15328630a34cdaa967b86d9611fa31c564f72863fc16a315532fa584cf3ad75)
(k 9 20 0x36c52ce28d386534cc516a1bb33af28eb0669b6385b50c91c536a0e4e12d40ea2dc2e99216f53c878b3a966d98ab483dc9b84d18af29ad33a18a1d4e4b6ab08d29ad4e42fab39431d62967795b1ad1d62fa6d92315f3ec5aa8e0c912a608890a596f48c3365dca98b91943bc9b98a6b45a9927585f4c935a668b383ed9b2a6a387db066b46b57d36d6114716ab8850cb52be43cbe857c77a9646c296bfa86d69530c10eb50ca982145199e56c75a962966dca9845d4b166255cd36a5a8afb220fd52ca18bb9fe9181decd9b72be2be695ad51d7d584774d49cd1595f4d6843c4d12a6b4b534a9c8a1ae276aea36a1c2b49612721392d2f2b4ac6859cd392f0ef1a6aca960ef54caf8645530eb4cc5dd6f4dcad8db0ef08b57ccda9612f58c0639929b9d6a9875a960c59c2d99ee16115f3ace2aa62bea59a629e2dc6399736ccd8858fb0e13dc704f4a6eb5ad2064aa6758779da1de6daea33e65cb1875a9634d711710a596b36d69031cdb5a5534c429656da133629e5dda50eb2d4644a5852c9b9c25aac29c9fac286093928651c988a3831d06ad20b534ab4a8e5d416e5fa6618e6a5433242c25a45aa8e619d613151c2fc64ad217e2ccfb21e2fa9c854c8ba665a4989396143bc8b92f21eba9b615b25ea78b7a8e29e50cad9bd2d2e28b4b6a2cc1f659c85272c29c20afa5e246b0859a72678598a914270828cb5a8e4e4a195334c57c19d4fc9ca1ed28d28a39a643c9cafa3c4c51231471672d4b096325ebeb6a21e48caf8db967326a792f1335849fb0a28656c51c9ca462a66b50f1e2615753b42246987f8d3246b09391230b4a2e43c59931112699fa3c416348c879da13157cef1e2ba99ab682ccb3a72166b094307897d6f44e4a384fc996b4a1b4a62850cb534ada8b093f614dd)
)
)
)
)
)
)
(br 146
(br 180
(k 8 18 0x2debba6eac89eab636e2ed4305f95d12e628fd2863669ba9614e3f47d9432162867f89f9430da0f4ac89e94326c3ec7f97e6383ac7d8bb48cde8488bf25e3acada7e50c11e48c9152cc539456c85868d0f24624675a7e246af82e8214c48ba7589f24657c4d91b52c52c4d8b73eccf0af94316e2fcff13d20450d0b3344fca18a59432f65b4aeaee27a50c91b2e6886790b1235644dceb26650ca59a616221e699432166a8a18a312329626cac85d8fb34a5dc48d4b50cd51fe13652ccf0a59432ce918a1ad6699ee13f5accb9670eb18e5b55b1ee56499812ee18bb1f63ad7f25ea182b2bf9ee59cc493f52cdb)
(br 100
(k 8 22 0x49826e16e9a8ff48c9797d21e4f4599835bc8d81596f4d3aee5fc38666d475ed37067b26b789ea7e60c5c416664c5185d5dd372f65bd0f0ac84511a31c678bd8b72fe5fa8e17e9a8ff21e2ee9fa46ae9430a328e21e918358c50a32fc498bf99e2fe43c6787ea7e91aba5bd4b14725e3264bd370b89835748da1ead9d62b260c8d95f09b95f2f69f95928e498afa862be8599a21e0acaba9197d0879471deac84b8ef10e3155d52ceb34412a2149f19e25c1de246aea8e43c5bc9ea6e50c3bc6796f52ceb21669848d5d0e49a50f63bceb1fe43c0ff16e758c74dc6995f19f3ec7787fa1eae91b564978698ef2ba1d6575474d435226ed095f574bea7a50c0a317e27d4709f4bceb1de34d4b3841de3ec8da8e43c1d66b47eaba5b53f0a18a314ea5a5e42cdb)
(br 80
(k 8 20 0x27a036933564a3982294858468aeafe294519c27785f85b9472be23ce12b67f8549f602cd6f266ac82dd2351ca1851c26d232fc5da96709ee16b1462ed59296137684bca8e0468a348cf72be46c879c242cd316f1ee3ecaf8afa7e1472ee6855d52ccf0ac91b21eba93d2724fc21e9e9471af0fd1f6e18bf2f29f862cb6a8e4d5235745e45e4cf9912fab388792f5654b0ff24652d5b36c1473bc5f92f52c878d2864d8b5dce11a60cf07f13e3847ba9609730c5997e2f669a8e07d316a38f72eabb85657f2ee5ed230e18e6b42a59594f45dc5189d43c9c8bf81c3785895fc624f0af6a385faee5d4698bbab29b85e57f2ee9faba18b24638462cd351c9c93f09196e1b451c9b8ef34d590618d35650f0d29c2a5ade2de0f08db2b2919a551d5d2664bc87891a7e50d6d0d999e36c9796f27e14631c7f8bf2ea4bcaca6e19e36d0f56ceb)
(k 9 19 0x57c91a8e4e40cf4dd352f22725d491abea58a38eb3265dc2144883823d8c3384698d51229bb7a26e978758ef1ee9a891809a759d139577075afe23c9783947d97e1ca7045f5dcbcb7aa591b0708ff3063eceb0e09c23ec72aee9989199340a67c7044abda3bad2a72ac8af8afade2be48c7d8975b451c5b4af8d30294dc764d189bb825c414b4ab78db9372e2baab2070b62bc84dd751c2b395b0b79a515f34a4e8ad95f1a6f6b825e4c8ab2a5864d7510f17757c43c7d8a359d4b0d79771c23ac6098660c695595bd3d0db1ee29643c7f8e135e48d5f2da565395f41d9342b78bebdaac9891915e45f56d2b67e44e47093d1ca2ee1373ac4dc5faee1b726e39430d353ac7f90f48c22c7f8ef3056f072abe5f5395645e4708cf1aa2ee2fa5e4c49714dceb56c0eb5dce19dd0f774443c7b8cd1a6354c12faac989159322bca96d28a595b034d791c2af95b4e43126a5a50da9e89c97727e59cad8fb1d6b6bc213f59cbd8f726a4f40b3126cda7e19a9e93543c43cb79a61fa1ee2fe759c12f2a396b2724d5231f736e21ebd8e889d5fc1d6bb9475e46cc6cc778cf70cbd85ecc35dd8952c1a633cef27e3955f052df127e4f5e93c274434c6aae24e41de3dcb88eb2de60c5f9c3745590bd98b7a4e883eceb0ef2be688d31aa3958927270417ebb8599235ac57d835644fcf0af2ec852ccf0d4845334559de3ec69834ceb3dc67c1e9aa60b4a27a1b32dacd95f16752c386c5875be26ccbb843d3d296f0b4ac489f859cbb922f0af227a4fc5dcb698b2de4d49ca1e3165e5231773265e54b6843bc759832b630633487adab8bea022cf748cd08919a12bea393d1234fd8b0564cbbb2d28f896f3a665d9f5dc1373eea583fceb4f4cfaeec98e79c13265bcd0b0627e28e6949f923326758d55c43542964dc7e9c233c778fb26a3546d5fdcd5743dc7f94317b246af84fc7f97d57d39085af2ad8b3a7a0fb51d716c48d)
)
)
)
(br 154
(k 9 23 0x5bc6488d1ee3c4ae84dd592fa5ec56d754f434c63864d5d2667797d1ee36d4707b86d8e11ca3dc9d5f41eebe917142235791bb26652c3bc8d0998cdba237a6bd9317f35ecface3161de43da10b3bae21e67c63afe60ade33e5bc6857f52cf102ee99bae28d8d32637acf98b30624639478afe37a3a26f59f59c2fd4b64443ccf933166614ba997695590e0b22b686789d18217f1827f8ef1d6bc8778e51c239643c779a61822dceb5655f1bb2be18a3bc8d0cd89959c5bcbb9a13047455f3c4d2aba2ea16d5bcbbb3617f2ea3bd7752c5ecd88c759c2de564a59ca33c70a461de0ef2b4e51da3845b4cf0bf3ad5f56d391371f62ea36c7d8e105f1c27ba965ac5dc1a716ebc9753ac52cb79dea38c714745c8793757c26e16d4b0609de3846d8919310b63849ba96508e08112e257c1d636850982a5992ae82745e4d99b617e4dceb52c85ab606da1e1d634d5f2b6a5a727e82fe919ee2d6246e19f62de67c878c35d46941f6588f71b6ba9892e226eac83dcfb0f72e27e91a1bb0f7574988878fb1ee9baea6244e9e2a5852cf717f3ec694ae83049b8cf574f72354735418266cdb18e384758d30bb917634baa6617934ccd8c31f636c7f8bbb120294deb22cfaee5d467d7f56459c4f8ef5c54b2de0ef4cc1e25d4ff1a64f56f0539a92e23fcba8a15dcd396752c4f43f475a966485d4b69794cc34a5d4d8aeea58a5a464c51757c0c95bd5f51d43)
(br 182
(k 8 17 0x99a861f62fc6790f3ac9c821ed094750457cf1322434ed1c32d2324d290095f35a2a49f94146c38ae49594e457c28257d1b574575393ea1612ba4cc8d8faa7250cdd69448c4fcb3a1ede821ea0923684deaea7682d2b7a5e02ecfb21e57cdd4bc75a7e2ea4fd3309f9b54bd411751591b65b84ca7e45c3b46da5ea18758e4b4a6f4baa728682644292f51c2dc215a54fca182d25f9d64cc0fe91ade23c28e918439f65a53f15b1f69791712327256d0f36c4bc504db2fa56c8795f3bc4bcaf8be9a536ced0ef2be3acb482f65f9d648c69d171dea393316950c9c9a67e98a14650ca38c11324cc51c6094157415a878fb02f6d297934d5d51c979433844cc878b494117e9f92f36c2461f642cb3ad62ee33d1b16b36d3f1a545cba9e20fb0bf8523ecdb51c9f8878879f605f8b226c8915d2b65884fd2321a4c9b6a09913f4d5)
(br 158
(br 114
(k 7 13 0x77a3659cafa1e2ec2dc8dade2cea58af8c8ab29c82a97b1c21f662c7f92227e85830c6d8ab43c7085b8e13ec16645ccf11e2ce879a614b10ad297e8d87f8ac95f43c214709f61465fa5e0851767d8c719a34d435a406d1f4af9de34c6d9130ff2fa4fd0b16f2b652cb49672b234d1b1675ac2644984dc4e97e2b55b2624fc3bd594bc4fc858b350cf1)
(k 9 22 0x15aaea363c42d6788eb5a456cb5a820eb2beb48e0ab297939036f01bb212f6447bbe2b49390459a62fc64ac21593bc448db1ee1772de3c5593ea624a58ada821a236c70ad28d97f074489504a58c9070b12b4ac21c23c43c2609429caba0c597b5acbf857cc14e444b521433ac6d857ca18591b6758f121422cbb982b485bc45d6946c5a52f2864e5597a418928eb496f36c624e12723b50d0f107b9673ec789b61e91c2d29f51924c41b69f96756445d6917721e56d4146cbf8ac8db2823852f1893ea3c4a5a72c28d083dcdb1c2b48ac828e6259136c709615a486b4a2d2684ac9c9057df15a4b09832b2d2992036ce8b52ae91b25e50c9c98331a6444e559694f17149508d85dcc91c236d472b2b48b59692825fd5d05dd412f6304b4aba52d616d436caf8d3236504a5939139236334e69f534a324b082cd61262a0860872ae87585acbbb2278939402724b09d12ba0811463d9926885187d8b71a66d8ed1928683c5912c2324c29b115f5042ee6a55b282d0a0113107214721e7b4f8a36794eca826949c9a95745dd0d215751590978b72be7596b1ee13a70ad22825658d15928664451c57c3254321a75ad21b62828db1223616f1de6497d564a58a39590c9236184eb5a4c10cd2fa0611762fca58ab1c2b48a5a821c264a1ab08b794b28658476932d28784c2afa645390a5b520c125eb798d3224e55931215f4344357d5840c93ac85182584584e15a41b6564988e15a4beb0ae282ec668850c917e75ad243c236b48d2ac2a5885a7eda868d910cd296b48759920a156caf9411f15a5855d4a5)
)
(br 134
(k 9 17 0x12f33657c919ba2de1ba7ad5f34a5c497a96296ad859a6616b0fb57cdd2b63ac4dc3acbf92f57d4b5a49887b87ba7e0c352c678a59b62967b8ed0c51da9fa5e04d92252cf71ba2643dcb10428ba246a59c26aa8226e3dc3dc384e495f52d2f0e11fe3dd6b2c207f96e314de9ba3b475a7eac8a0834a7ba82b08628d3565391432b22965aca38b10f728e43c97ad26d834d690a1ad2758f72143ac21e6d8d3244c50a596912f5645653936c564a19a63dca10c51fa64858467992214c89393b46444bc639f61fa6450f06d96116e5ac9b8998db146a389bab2b49ee6aaea057d2f18216ec29ba3556117505acc5b4ab48b48b595f694fb38a2d2baac2a193115f1aa0fb354baa865bd5906eabe9c83dc8b92f2e2b096927227e45caf9aa13f5acaf939614daa82c6829632470ad2da93909c9612de5a4db3140ff51c7b8ada5ea587e84b977294374314fd182a595b5a40b098b51c8795b36c709fa2d256c76a5ea0825ea5ac29cb4a0a395b694a596f2726d99a1d60d2b49371da2d2ac9395d57d)
(br 174
(br 106
(k 9 19 0x314db1268788799e11a24636dbb16e1c24e9ee1fa1751fabba1e60ccf85fc3f469aee7ba461671ee8789b1a66d84689b1a62ea678e59b68ba9615e26c0b634cbdaee2dcbf0b71b567cbdafe2fe1f613a5b8c31b62b4890479ee3c52343c48c5f8f716e374cf5ac3ec8b8dd19e2465fcb391752d5f2de11a3948987e89b2de6d90b56c22e43c48c5b9f637a6849191733c44c33cfb3742f666cc997f15e5ad2319e7ba829b88786e975065d0f5acba94b3ecaf92317544c1a62fd6b2ea7ba6eac817c5b819c1e97e709f633c12e918a33ee09b48c5197e34a054d33dc3ecac91b1ee6d845d4b32646c2f8af07d89b3f4c48b71a67b88d8599a62462bcf738541057bea6b41a88316e27c0ce25cbf3ec898898cd33c5a4246d298315a3847d9135fc34c5785189b34224cbc97e7e9ee468b384fa26091887384679462f63441f4c717e4d8b716b26e699ee36c1a63dc7094b1a24f8569ad1a2679f66ea8e2d656c6e94b4c43c46e869cb49e248c5b8a092334e7e8c536c2827e8c546c1e2b596123617e5b8dd33c31c17674d6b246788dd1891375ad0b2be24636c469fa7d868d6917748ca084485f91a19a264518b1504fd3dd3f)
(br 114
(k 8 14 0x13f174bd8e110b11a5ed371f60ff66c638b711e2b2b495f0cf17e1676247d9ba1771de879e21676f444ad257d3f15f4c438419e3bd773065d50f0471c22ce7892228e37e59d775a54b46c1a65ec9903fd592264ca6e17f21d5f15227e27e2c444cb38d31de4c98e2b65191b2f678860cb3b166ccbb99f34a5ec8d4e443c6d93704dcc51b617e6987d95a5883acd312e408758d32fe36c8902dceb2fd7751c988bf8db15a20436c599129f80925e4eb22ea3852cc33bc878a3a6e4c49c93f234fd)
(k 9 19 0x898ef615410850f71231b6d29672169f9ba2d2a38306c28bb8954fca385bc950af8fb2164aa7e56c98813e7d86131c7fa8eb59ba608898db1ba1411e26d8cf0504b496ec295f3753f2b24c42ee87823c77aee1b634d6761459cbbad2a58638eb2f65a47da8e8d86d8e10bba7e60caf89bab2584bd8d48c198926e3129f85f8db1ee4fd4125448c9b93f72467c7056727eacb0a6ea722de0b70ee4aa7e56c98830cfb1fea38ed0624dd4fc9887858b2d2a3a3617b4dc10b33eb596f2e26ea7e1693754758426e60cb097b375397141467d44495b2c28d99a27e4c43e26854b272e689f96b5a4584f29923ca724c487d93f0db0db3054b0db1c2715792720bbb121a9e92e22d61d13846d97b0b7272bfb52448e48db1a6eca821391712d6a09b61b67587d8892fe7087a0b599f224c59171ee6d977026b3670ad21822dc4c8891373ac6246a48907bb36b49c24692ad29fa0a3ac2564a59ba2825846ea36334296b09790b88bf36c70ad21de3065acdb169385413f5b50a5a3630444c7785b95f2ce9c86156b28e57d1b09b9d636c77952a087d4d0a7252cf11a9284614d29f53420ef2fe769172163ec7b8bf98b33e4c4db504fd5d41c22454128e34a1d636cb4a7e504dd0cf34e2eaaf86795f1e21dd3f0c91a52eaa0a8e28259c788c9067aee59d0f52c59cb495f0bb95f30687870ad2a58bd8bf2bea086d983183624d98d494169d3f3751b03bcafa825646d9221de5487a47892221454b4a3844c9c518326e2ce3066da7e1d633d4102dc4fcbf2bebb96f3ac8b8db564dd4e40a32fd4705190a284b702c8a10da5f8af48c24687830c9197e52c579d62963acef2726986494729618b5d4bf9712de2fe2dc6399311e62d4748c282509234e4db3f4c5)
)
)
(k 9 22 0x66c919b657c57c7791752c9b812e5bce557c43c6d92f1d65c47ba9618ead859ce53125aca5a6eb4845cafa96704a11694c49c8584b397f5049795b0b7a2ea59230a128245c648db3bc4c42ce60cd39b6a593743c50d0b09999f51c978af18e2ce879f61332de1426a4c58c951c31628469282a59b67b85a4d38c5246a38a3a963dc2843bade43c14b644a092a779a617f5a4ad8284c5132204c915f34c1692854b24617702ab495f34c953ac3625fcc28eb0c88d346c5b99eaf8b78779b32263fc978eb52ca18334ef0d344c7585ed1b33c51a82b08a195f21e4dc66843c60a6e46c34d4b14b50cc90c128678ab24e4ed1a20db0952c444ad2296584af87b8b75c54135452c57ca1a622649b864c64d1b1d6a38d999b21e5dc36c699122054b15f17752cd096b26e5dad22862be56428c26c991027f8db4e4879da72aea2c2564b88a094a4e417752cc99333665ac3ac209e519a34c7095b5a4af961272d28b497b0db0629b634d691475854b6d47740ef26e48ac25a42c4d09a9132b898aba9fa0d392f14e3bc7b9b626e698725612d270a96c285841a31b6879375a477975137584fd52c2ea52c0d2204448c53ac0524bd4b3ed691de62cfd51cac9cabe8dd)
)
)
)
)
)
)
)
(br 248
(br 206
(br 146
(br 100
(k 7 15 0x24c3f8b485dd351b32862867787799e48d69322a5826adeade46c1433145d26a204b6aea3661dea593d2b618e2ea77a86b4ab2758ba94316919ea596d21651ccd08312650c1ac528872bc50c6f414310442aeeb4a9612e4d55b14b51ceb34419e304b496d11aaf867ab251c43c9b8b799130e5ecb6a8e7590b34c0af5d54b1b71d6b4868d5f2b251c14eac98728ea5a5e33e56d0b36c01526a10223c518850faa5b7aac94327a614e1)
(br 80
(k 9 20 0x5dca592f5a49cab214ea19471473045288d93f2d231c5a4574ac8cbad277a9630667caf8575892be9f9350cfad25d477a965649ea1e6d85a54b27e9185b50f1de8586d9fe0a957c3029f98926a4f55d13d2ba67cb4a9626643ca583d564fb05a5592d64fc5a47d9671fe4bd431832ce5645752351c564d996952cdb3dc3044b94b15227e51ca59ee139564a594709fa6e52ca305faee564a392657c4dc5d8bb8a310ea59867799e0b33ec57cad96b2b28786790f3dc4dc32eafa9650c33cae96d2b2a39de698a585d4c896d132ac93d2b627a5654764c3229b85fd5d2ea5bd4727a28e0ef5656f2eea595b30c43c5dd3712f21ca31372de4fcb494b48c3124e49f94757418a4bd4b322ac8adada2862fe6cd5d2da30d2315b30e50cae9595a4db0ae96f51cb696916f564d33ac51cad96b0eb30a27a4dcaf96b1f728ebb9bd684e49c10bb8c48db1a63ad0f56d39302ae8ad805d624de9a53ea1ed0f56d395b4c885b84a99a376ae86d1232ba5985bc6d9331067341499a29626eb790d6f591564e1)
(k 9 19 0x70428e3fc498758e11043acc50e89375ddd96244f4ad9b36841ee34c72932c0aba0ef1d6bf9a11d1342c198115d7655907ba6e4ccb795f181564a1ae26c45ac1666254726a048cfb51ce51a130270ace0879d634d4b56c304678699d6366604147684b37e4af9c29e89ea72ae80b12cc438bd98148c5dc91b0eae95f51c9c89c8eb56d6d7842bea390b08d1232eeafada1c957d3f1751ca9c97127a177067aeeafaeaa585bc8d2fe2daf699f0e510a2641d6d68b108235a57c9991246823c1d670ca1b5a1e88b224e114ac089c97f3022fe33d6f17f3445bc18646d6f1a2d09c25b5bd565910775773a22ee51d7127e1de5dc70ada7655f0eb39a0bf96b33626ebb9937a4e88b5ab64f475ce8bb2d4817b3ad3d764adb12ae9910fa8c1574adae219151ca1ada46b4a0c31fe3667598a3547b86049799a0bebb8bbade778b596734c6241975fd5966cd99232ce137067a6e629d63547d8f701198628ce99debba960e526634cc32463547f86d89b0c519e7d8fd23634c376618d32ee77a96af87295f1fe2be5bcef1d617e57c7785f5dc624315770c31b6af87b9773bc33c3bcbf4dd4b5743ac15f59cac8eb43c9ba963fd5b0bf8698cf1229bad659cb78378ab17ebb86ccc9aee36d4b1371fe36cb5ab601498670ce51a21ca1372ce728d130db30ef2163ec688c134c6dabe0255373760a9de15f336c29811a269ab22f64dc69833c698d61a6af82b8bf322ac8d0a961f4ef0cf3dc8d4f40f72ccbf99f30e6056b0b398a65cb68f70a33bd770d18db3dd890bdb6668c91a9619e0629cf3ecdb1ca9986a86a9b65dc7fa46af8999891fa1376247e9d6ada7e0d98ff57c5b95915912e1eea59b625e3dcd51d67d81aa36c9d166ac96f27e57c57cb78cd1ee7fa462be59cd350d69)
)
)
(br 154
(k 9 19 0xe51d612a6a9fa5ac9e9432722864e46aada2be51c1b119eb3a9656c3ec6aa8e29657cad8fd4dc85aea4f41fa57d4b14b2be5ed435c40eb3eca5b021de2144e87b93321e3bc5bb7a13a24656cc197f2ce5bdbd235392d63b650cb59aaacb2215f21e3f4a18b75d450d5914b1912fe9c9433da0f72b2bf8bf8f724656d395741fa7b8ef286b891ae68354ba98157c51d5b2721ca0fd1232eea59ee6a8095354f757499ad650c9c93d16b6048d69408bb36ba98952ca393921614734c87810eba89d36d4b2b214b5d4aca861b66284c460abe4dcc73bc2fcff17528e50cfb0574aca963ec5658514b2c44e4ae94b48cdb3dc4dc9e86946057552cfd0ac96752ca39231fea18c53b4564518ad15f2ba37a615594e4b58fd38457c9190f1890e1a9677a72679420eb1872f624660d5d17706389a17442b523ad753fc33eae9755bc2ec63ace3da0b6baabe1ca0ef1eec897f21ede833c72b9217622cd18c2a6647b3e10f33e47aba19b1a233d0f5d411ecf99b2ea428cd99f3224ccad97528d5906f5d13926157705f17765d6f10f2ee3ac5ec33c5186943c7f9860b677aea6254b4e43dc59cb5a1e0cfa467bade0c58438bb92261a1e1f633d371eeba8b795d0d0a1ebaab26254b2da6a8684bbaea0ef1f63fc75aea16f5d58157c2ee3ad3917742e59d8114b1d6baab2a19e209e8db57c3dc5d4aca2ea5a8629651c6f57b30215f28e3ac9f102ba9fa42cc9)
(br 182
(k 9 17 0x2b210f6854134a6442864bd6943464850ceb1a64e4978979c20679bb21aba8c957cd29bd1a558457d593b43ecc39a528221a2eed29ed57cda96913936a5a476ab26e85d54137a5849c94714727e402624d68a91774fca0a3613f715393755d15f13f584574ba8e48d0aea4349ca8237ad283ad5f2c26485d4a110a28e58ad26d8b48a08c92fe2c257ceb2d26d9de1b6768af91721e1a52d2324eb2ce2ba91a8e4cc9c9a67e98a1822641826f4a08679125a448ac259c5a5593dc1ee1ee26547374a09b60d314e2fc893342825bca390f214e10a3912ba87b91b06a59f2f648cb49ee1ee36cfb3741693dccd234ba8de83dde73765c4b103e9c2265c907b912264e48fb1e2d282dc4d9ee3ed755043dc8d9755642ea78a6214136c2d6d096934a624f10b597f694694b70acafe625693dd3f5741a12be6255d0a44c4369750c717629c66ccd1364482ba584fe93629c890aa08a368ae961214f70c88f72249d0b313a10e274f72365885d4429ee2cc4c9a513a7da820896945991b26656ce13f4d5)
(br 158
(k 9 18 0x7dad21f6ae82b4b5ab65a42d2ad96b50436c75840a82ae84fab28d8cd9692be0eb33eb49b12bea09594bc9c852cd4a361c228487a7210b3048d9e23eaa08124ef1b65dcc587598b1e236d1b1890bb8ef3246da8e57d2f5a446c9789790f2f61a643cb4a364e55b27e2d2a5b021c2504778db1920eb36c648ef5a43ac6d8c9305610ef1ee0f736cf11922b22b26d97b10f22e22e3bc578f127c45cc334c2cc758c93851b0ef18936caf94115f56470a5e1893ea3c55d2b252d3961456cac82366d8eb5a436cf15749c8e119272427e36c8dad62725087787d2362be978af8ab62d690ef1ee67c64ac2d2b8a4a81b6a394b5a45a561302da843cb59670db895774daad2bb8b4b161a90d29a96dce4aee236b58a156cb49411d10852825a52f57d8509cb526948d9810a39a546d410f134a50aba1da3dcbd8509d62150d5d44bc24c619f62fc1220a4fb17e6d87d8694ef0a4d10c121e668a38b09de564a19ee14364c5b8ac95f1828793717e758b490f0931b63d2668aca1e778564b09de7b8d10a39592be58451943164eb1c26486d86d272036c551ee60ad23b470b4a2d26683b475abeba94216107b8bd90a31c66902585a515f236c28a15a4e4975504a50668150920db42c6988228656975069882124ba82946c8509b1a62361a86795a368618c71de2b426ea38a189b1de25e124878b73662365f89b0a459143565910979432ea775d317446cc48149dd30c858a38c766c5d5a15ec9103bd2f64c46cc30ad50c690c9a362dc1562dd7b29c21c9b95a1362162b4352ea1a5216c48eeaee117216c4b16236ba869abebd852408342779131febb96f27e52cb3833c2e8db2645886d322af85fcbb9de36c699135643bc69a360ff3bcb48baabe09fad257cef2deaca5e2ce57c1865dc639fe18e978ef565433c4e5)
(br 134
(k 7 14 0x56c758428b88f74bc6aa96b486d87d8cf17e3dc5c4af92f52cdd09d14a64ac21ee1ee9f8af8a59b62967b8ed1c29787095a1ee3ba448090ba2c43ece13554113f0f70e12bea58afa7e978a5ac2ac8ad83154b0f7505611610aa735594e43dc7593919e1612be564a59f66840b71a6564a19121431366949112a1e9aa7b8a18fd07ea8e28c87b3675ad221e1a15a450d592726d8cd19e3dca11da2863b47e8f732575)
(br 174
(br 114
(k 8 18 0xb73ec698bb981312a59a546c60ca39a13b2694fd0b72ce28e59c779a11fea5ac21a1604d29bb33e0d346ca38f4afeaf82be45d8b1471025fcb0af6a58a39676045ed9f62452c52d1b5dd690b4a363f5310355611693f4baa8e9b8af88b8af9671a6a398546d5908d8731a52ee42c49b7a225a302dcc4a36488d51123f4b302fd5f3367e9592ee91a7e34a9c89f84fd591aa1de3fc3bd3f1cce18de89fb8a2e97b46c0d1a1e399bd2f68da621bb3522cd971aaba9370c4ab64fc30a0d46d9322c45698e2b651868577312bda72788bb9470bf97715a8788794634a306bd88951c3fd310bf2ee2dcc4a7e2cd1b26e0bbab22ee56d1306936c991591b6448a94e4dd)
(br 106
(k 9 18 0x2b88b10f3c4fb2261a6734e1030a679a665d6b3dc314afaea30630630d5f1b61c226c698fd0fd36cf7048cc53c45fc9190f3dccf046c87923684f111a3f4708dd0d31ba5a4db45c5fc7099b1ee45d3752c36c69ab64c434a3ed9f2b617f5ecc48449fa34a699ee2d628c5fc24c3eb120c71ac3e9c22d25b84c8b70b2699ee46c1b634cf70b097f224c71591a2679f66e82ce699c233c1169b88717b19a3f4b4b4a7b91a5d5470588893f4224518c1374306458448c12dc224fd3dc2ce60c36d695ac2be65cc5564c48f715913657c6da3678a7e1a510434a428452ea1b4890d313623c4684292a0d430a4dcd29365d44a85b94e1b62fd672242dcc48fa7b8699a12ea0953f4e09b67d8c283ec6d2d2614893926e81a6558bb3425d434c4d8fd264f716412a4d95f1a65d4f104dcd3069ad626424895614ba9e204d966da9fa1fa30e4d87d3dcb112316b3743f4b306d236334890cd8234592fdb717b0fa6e8e09a9224e69ee28e11e5fce69ee43cfb38541)
(k 9 20 0x306c28a3860ad21ee2dd370931a6a58c985dd3f3065bb0a6e815b44c1eec4bca28279d9f3064a82dc87b12e4867c9faeeac83067f9370bb9832dd3f254afb4a6ea720f72826e947085836c6189f31c7fa8e4dc4693125476982b5811269a820cf1a63bcc186990f25541614788af8fb1465a4bd94b21e4e49f856ca0b060831666850f2d2a5913614dd46c2c214b2cd1b272564dd0770f710aa395b0c097143cb493f2b24c40adb12709712f66e96951d1b01ee6cd892169f8c5a8e6eac21612de57cac9ba9c92ae28408a11e2584cd0c09397345acaf8ef2163ac9bad209b9d664cad8c4a7e3526ccf48c152c9c8b885acbd95f6a4891892beeca821122e2758d49f53127091a1472844487b8c99712fea58bf989142a39b61b6758cf9c53365ac9f96f32ec5ad24ab4a7e851cfa9415a45ed6109f94b28ebfae2da851c5ed3727e6e8bd9e734a0db2a44a8a150417743d4b28234cf10db1666dcc39172ee1ec2dcbd8c71461693520bda510e508bd952a38a395f504604bb9892823c428cc49429f9ba8d81231e29f96f61467c624db694dd2ce9c84fc699477340993166d8ed48c4fa820692726d9416943bc246b399f0a1504a58ef28e6dad27e98a0d31375653915f52c6081a636c9c90a548f1102a080daa08eb28e694c528436ca39f53426a4989370db1de3ac48d9f0db4c5410cf8c5505a53f575)
)
)
(k 8 19 0xdb57c64ce899b52c33e68d5f10f1aa34c7784ba5e3ac1ee6d89795b12f5ecb3b66c4a9619752cad8618d32ce3ac9fabecd86dad6b481b6324698ef1d6a5ad24cd71025e57c91b2ea5ad29893905090f30c648504b396951c5a4998ef2be5bd611912461deb88c550cad8b39693026a45042e2c5ad24aa966d851c998a39ad504db0b49b6a59ee2c25a4878ef15f1411315a5470ef56c3bd4b1414dc951413dcd30a3ad216eb08c930a56c584508cfad2628508cdad24dc953ac30a3ac3070b9a12e250d7757c1d6a583bd9f2ee25e3bca350457c34ac597b2be59d4b26e67ac2062b0aa59430c2a5e1de8d94332443c8d9433c5592727680952c5715a45c42c8f7504d50afad214352caf93721e0d219a0e4d29fe36d393b4e51a2ba8dd)
)
)
)
)
)
)
(br 146
(br 90
(k 8 16 0x86952124448b697125e434bf1420a31363688d0ea2d208f5648d09b88f5653513528e7e9120e41d43e95213631c2e9327289e8fb028cc32862cd4721e0a130c4694348ceb216698a184283d9122844687d33cf719a12330aac9350855b448c6184297e27e538921a61f45f85229e3ec3ed330bf25eaf839aa5b0a6f49a821e9b8da6194756421ec28ff01dd890ea7f8c31a63ad6d4e46b4c28fb39a52d3d0cd07a6dc6149eb9a51c31284b08390368850fa1c8a12a4e1)
(br 80
(k 9 19 0x44aba86460cc4ada18956d392d287887a5e51c4e45a46094714a6183049f8a32d2a795d2b21595d4ae98728ea584e8a927e5f9b614a42cc73bc4dc6d9fe2be4d44fd47296296b48b194b21e5a53d2ba0c331c1eab27d858cae83d9892ba5d49ea1e326ac8ac95d5a45d4ae959266312b4a962b22ba5b4b4b362ba51cb148cdb3dc2ba5acaca1e48c2d26086d09731c549f627e1694dca5b2630c52cb49467799e09c95d1625a54f43ca38b38608b351cfb0870c2abe574c319f296678acad233612661c872de4dc973bc53ca585ad471f753c296679696241475d44919a589b67b9a6062a7ebb89bab60f74dd4f09352c9192f030cfaa6eae891adaa385b9750d39395fce69752d262ab2072cd6a8eba83dac62ba6192f189306b4a9627e2d2a58c1ac656c6192f2b2878ac947186919b61a71866d8b714b29e166aea8e0da2ea4c8b7564d33ac56c6d9ed04dc7fab6d2a7233429e7e8b3b7a1471f66b42527ad28cd0758c198956cb3a1e58c34aad93f57d395b4ae848c9b828ecd9977146d112bf9672ee1b30929188915f25e34257d395fc68c69a86255ad00f6d9a460fa59b7a24665dc54d46b53d048dbb2c62cd5d27a18ec28b188d125cd03d30a0e60f46d02469bb6650dad33591564e1)
(k 9 19 0x57c698e139a3f41f6384897b457c57ca3b5a3acf4afe18e5dc27eaf97739ad296726412f57d3f1ad51cf683bd5f29e67ada1de59cb690d2869c93515f1232ee4d54b0e534e72d475d40bf6bc30c4db662ac26e53c4bd436b4e12244cab227a0970fecf8a333c3e9431af28626e9190f1230bb96f52cb1860a7a564fb14f2b28699e758778296518eb264cf0da2c4c505185b4b19f6434eb33cf7067a6e43c3e9433347942ceae93d6b4da866891a9651c224d6ada2a49eb4a04916d6949e86a296d0a7206d0d992f124368ad22475b5a0f76b4da96727aae9cd564e1051c890a59126d425e3bc70c5f9d6448a364459ca394b685596b4e68564e69321de5641d6598fd51c8957452c7e95b694e523425e4293d16d22430ab394b25e4f45f89186d30c33caf8c71fa449ca1fe33ccd1230a5abe564e534c1f6679ee21634a97858c7bb122245b4b095f1f697a7e56442c25cfb1a6a18979890b93dcb3a961e91ee878d317e9e9b614f86452cd0aba61453cfd2da77833c7d8bf286778b69a629610d50c9793f0c325ecbb4a574db12429e7f4e28729856f486b4a29eae86fcb38918cf52db534a468a18f71deb68d213d0a43fd8914f27a50c53d8936c1f67294331c0db0a4188850d27298a15e052314e533c624afada33418536d4b12f50c9b9fa31221e42d4f26e6987e92f38650cc49ee1fe112055371c57f44e89b8fb296e1834c6d90a2744497e7786fcc494b27aae8f72da4696213f29e52ccf17727a758b592321657cd31a52be029695710892b610a1a50d0ea0ea4a8a50e4db30569)
)
)
(br 154
(k 8 16 0x7b87b89e8a14dcaf99e45c8784f58726e33c67d5d2be53cef078a8e53c9e9da2a651c8b96729e14f66cd79a543caf9b61235b4ac93d1f624631c7f8fb0ff0ff2c652c994c418e4345d56d37a509821333ecb736c2de5b59f14631c999de0f1304304599a64c4779231fe7683fd4b0a73041ee648db2dc3dc7f91614f1feb19536a4eb15917558c568b72de2c66953d3942b4d89c2a186088926224651c648afaea54ceb0779a648c6390f22e7687250b0cd9a919b6454b04d8a137a3bc75b22a99470a9b0a1d486992ba9b60cda1e3ad91262728698fa89515a50aba384fd034d0f2662dc2966d8d3246384a111ade8b50c2b7a57c8681f53bd532b2de9420879a6768cf2b25aaea2be644a19235b539)
(br 174
(k 8 15 0x19e4fc33cf13a22ccb09b51ad30671427e52c53d531861c22f64c966745c52c61c52964cac28d9ba1b60eb14b28e6d8a1172b4b8a3b4fd01e2e9a7ae197b1425a427abf85689939a3426e9697b412a78843cafa966e9597151b16b2a652cb4ac215f714bf8d991b2c233eafad2392b59fac286e8de9b538ab48b098909eb122b4b0857cf4a1e37652cc596353cbd932224dd14f0ba05d27a7a4a7a1e4c83e95a5ecf119b09eb82684e6b1230e568dd8b3112b0ad28d8da8e28c31b51b6314852c46145d0b231236c53dc536a3a8c19c536a6846d9121897944dc989471de56877b6a469fa7281d47585fca38926d9fa3b436ca398a27a1b505d0ef43cc39caa593d28e3ad1b3c575)
(br 182
(k 8 16 0xa993f25eb08c103747513a8d92f14f0dd4fd613b458c0ef1d6c991b2d6c89a54ccb49313f43f53903abda4e53d0fd3ba26651c30a87a7a3f42a898a1a64828ea996348c878ed191272868c49a734a6853d2843429e9e2ba8a395b0d29ed5a4c91a634a624e121e0f651ccd8a398605099e7597f0c33fc304b1a26af8978624baa5e18e59d3956c4e54f43ced1433c427243c509da3c4cd059a7250c272584d6b4a6153d3742242ea448c133c508c913f2725d4a19d63dc2269c87ba866ea1a26250c619390b4a5e2ccc90eb16648ca186f5332b6a39c224666853d0f1d651caf9da7e96a2d2214708cf1a63ac9c850d7534a2ea43cc90519a633c569e27681fe4fca350c0f654c852c24fc36d43312768694ed4e4dd06492f3ac6d8b30c728e4bcba845d336142fd3157c12f28e57c590ea758b3694166a9a1e051c5fb8a2e8410bf28e589b607536c174c93ad693f4c5)
(br 158
(k 9 19 0x3fd4b3ca1f414b28659bea4c8b1003954c997d5b13c414358cac932584dd06d8ef3042867d8b49de10a758e1324624b09ba04c9f63049bac20a18c1584eb1bab490f07f8f71615dd43306b18b0ab218350ca3a965a8c48b09ba38450ca392f362788296a192f264b5395b50f13663127b4bfb466441695acb7bda0f121e97b6213f34697b122f64fd7f0e89a17b4306df8e53ba6ccd0b625dc68cd490f1cac4a3627e1ca33c6e8eb1de9b844d773063bc6da1e9cab63da684fa9770e5625431872363da6c52f2fe25e61c7b977272a1ac62ee1de395692c61ca58d430e08ff5dc36c678f758d3952c1821ee3fcb36bca185a48f0bdad65dc132979ca6b45ed4b2cc51c4bc52bea6b48d8e53ec5a4ad94b27286b7e26e2b652ca19693fc498ed0d1ade66cbf943316a38b4ad6458b598905fbce6c4bd9633ec4fc59a6e0db43464869072b125cad25b8779373a252ccd585a50d29c14e4bf8708f12d246c698ef5ac1de8d96f26e06858770ded5ac7d48d92f6c41c26ea72216c88f3b36a983753921e5fc7786bce097f34e685395dd4b0b49de38442833e2b4e14dc34899039645395658509bab65aca38b70b19b639458cb39e21ee45cb399b52d4308d92f272ad87285b9a921e7daa6584ef10f0bba5e43cf116a8587d8725533527587296a43452da562575)
(k 8 19 0x2bed685a8f1266c2860d4339a0d39131def59673255f15f6943fcc88eb2c6918af8b71ad12328d432d56102a8c532444ae23ba734734d49ad2d4d2a722866ecb39632b652c5a89b8744d68ea3ac529920d98649ee7d91754cb5818a48d533ac5bce14dc3bcaf83bd53324cd9cd34aa5b0a16b614b511ab08baae226e52c17154ccd9930faaa69b94b324eb1930b5967142528853245f854ccf96f2c657d972ce989612b606d43cf59533263dcb896752cdb5a49c9fa16a25e3baa984bd376cc10f54db352c38aa999366d6927207ea9639a9c84e47e912264e69852d4ed26256457ca19e2ba9ca3740f71d69f95915f54c57d4b58414f3ecdb075142709711ee97807b8fb4bd4f08552d692c26d8e13f437416a2c4eb0a318a2d4dd112aca7213925e7685a99e3fc644fb14b2c2192ac9ee1fa25457c679592865a8a595b2c2d28518fd644eb5d50d)
)
)
)
)
)
)
(br 255
(br 192
(br 110
(k 9 18 0x509b50eb50c57c11371459a365849cb7a628879471392fc4fd83226d28a9b0a07f51b2d2c49592c2844850a9286c685bcd69690b72363045ada34fc2dcfb5845dd630a10991464a908ac21d660ab602a8c125442a721f6b0ab206192a3dc8b0f6939564b18a528422c5dcf69393125296ea1b4a1a63dc858a990b2c61171ee609b1312d2a860a584534a4c8e11131fe3eca927ca9ac232226e43c7fab6186b1859ac250d392d432e4c85694330c858a985d286d8852cc3ace5a41a64c9cd56c6d5531672965a5436241328595358426450ca9bea2a6c4850c996945488b8ff1a55657d4e4e50f715a30c1feb58bd96b18634abb99b322ac8d397f52c2ced08db31643d534e427269cb5aee0d32ce87aa68db0a9e89f8b52a65641425a89518a0c5284528564a12dd850c395f312b690a2a6254528428b5614e59129c9b51712b25849c87f8c71eeb6a861612243e8850f76944e4112af9a5272b09712d2c29b512a60a1a27a5b49f8a90ca54c30cbb8f6a7a54c5dd4f27e8d85ac992a6b084f45683d0824c828c7597b11a312585633a254836c6794f1a6878eb18e28ebd9322251b3945ecaf93f042a1e5a4bda3627e5dca993d384b092a1691a4208e897d2642fc1b6e2b12234bb811a324850db18633c9943c5dd6952c45d5302cc6495321461b8a988788c951d1b3155d)
(br 112
(br 154
(k 7 13 0xafaee54c918a596328c31a7b8ff2b448c57d4712353c2eeb786443d674868b55649e85659d1422ee3bdbd16a4f4bea962da614da9a510f30d630891621d61e853d2316650aba9286459d0af94767458db534a528d2b0a34ad0834c7ba964dc598368b22241b4c95741ee918db1663ad7d3f42da918a52b21f563430d6d2d424a2d450ab2d28386275232c62ccddace53cf696d5f539)
(br 146
(k 9 23 0x15f285e104fd5f296fab5a6141fa7949b98356da50a7ace7b43fd632d657d7d04dc6d37a614ce9a52840c328c2c8da3957d0adb7a12f2f657cbb96a435ad062ab62957d15f34a46d8584451c6d92f2ee3ec5f428d4b21a2ec6f43685088d6749789521a294593ac6b44bd4b29ec2b2232230c14a6f4a393629cb50b5186be83221e4dca592318505190e30ab194219f11e5a8ca19d1b48d73456c0ef1fe518da508ad94abe833a1e95b48da50c407ac88254429d656c5296a2b630d7d0e4674be87b0c502ee9b9463683d284235a50614a14bcad96a2b6314750d318a2d4853ac5f44699b18611a30ca71f617d37a7346d342794ad99d30a50a462484285283d35ac88528ad0a527d7d11a308c283fc9786197d58ca397b3ac1066d4be8eb37a5faee6159122443426ed684517f2f25f5b301937ae49b530a6744aa46087a6e51ca58db5f42858556cb156456c50c9f8f728e91831cff1a63bd5f0d689f25e6253f1d629e65c4fd6756d0f0b3326614759f6b68ac85f9371f6d68d32da17e52c918d31f63283fc3ad59246d68a38cd3227e86d15928e48db50918ff2ee2cb9a30e6456d23431c46854bda1a642ce55f451c14a668d31fe3ec590f71fe3ec31d2f0e41a67b8ff18e23c538fb124b55845ac1862dceb56428c618979d62b55b28e16716f564b197e36cfb15b28ebe83acad96f51c51cf7216698a38eb0bf34c8d8db1ee3bd4b4f41eebb95f1de2ee57cb5a7e2b25e54717b4f417728e368b33341e8bb95f0b751df508d15231c51c9eb8610b31d5b1643dc879371123ad5928451c5993d27e56c2c66ed4b27aac828c3db861a630c7fab638643c6b4d09d6ac91ae685f8b39772be3bc9ba9656c3acbb9230bb97e34cc490b2be6a4ada6ea783acbb8c30f748d370ff2cd475f55d)
(k 9 16 0x2d2167142b4a8e3da9984dc6990f3954b0859ca695390a997753ca583ad4b26e11752c57d0c9dd4dd5307d8f726ea7ad6b483acb534a29667cd2ac29cb0a30a34a1fe6744285659d18e36c225b15a452d616152f2fa30a0214d6b0a6952f2faa794b5a4fd2868685093912f2d22b65a5472464e46f428e50ca110ab4b8a1633ec919696d4599fa0b1992af96b27e4e58518a30a2b654d2f1c550c7ea1ab685685295b1771de15a584fb0ad4dc5fad234c2242252f15a4e4653944a826e2ca5e0d31653917d2a454cb71690fb286324b48a95845bb6a5a8b48675371923ec3ec6989546c3ecb489f0d25bac20af4bc490a50ff1d6ad861ac619cb08b72fa9cb4a1922845647a48dad252d9d1536c414a3acad8b72c6d294b4e5854f4028c592d2a594f284429fa4f423664cc495a1f4b59611bb16615a1d4fd1c513a2cc06436cb386b0f4fd2247a5615a42b4c48850d30a389a759fa1f48d39432450852c878a394b0f62756946ce53155d)
)
)
(br 114
(br 174
(k 8 23 0x2cc4c9892a67350f3865ec1a651c3587f224bd9cd494b08919a1147224fd1832be36c33cef14f66c4dd0b0bba9e51c34c51c778c72ee65cab0a5b16d99874947944dd2556d93091a9653c56ca7b26f684482e4b11121af23c65495c50fd1472963b567316d38678fa8d39672be3bd2552c2cd476242be3bc43c779faa58b387ea6e2cd475d45dc859c53125644dc5c85cc22a396e166b5851d3712519ea590b58415b2ee1b659a1e3f4c3a968dafa2c22b4618bba4a1b630c311fa33a2b4b09252161b67e91208d67415331c893f53108d1e5494ee8a994726e52cfd1a4564af9770c51de4dd4b1774f49f8a593f23486422e51cdb214615e90a5afa36da30759125c9fa3ea51c296878ff29e4fd250fd0d30cb1218917e9f93d1373f56b06d8cf2cc5f86d8cf6ed1b2c56916729e51c1626295f1de11a1a44c8a90994fca994f6250f1895ec2cc2c8ad5a4f1)
(br 154
(k 7 14 0x918d302649d16a618eb3fc77852cba93d3fc758db1deb78c4ac62de2c49e95f28e50ca78598db0991b67592315f15f674cf0af99e77a961a536a5f467a7ab1a4a0f642c4686da862e4b705d46997722eaf8295750caa987796f50ca7b220990bf1664c4d318eba96a2341dea5afa7e82b259cde9c52eaa5b2248c1235659d37a468548991fa5a8644b39a60db1a66ed6716658d4b5f539)
(br 126
(k 7 18 0x778224d31d64dc9190b1debe85ab0a11a1772ce45d4b18e4dc2e4b38db51d7d125694c6848c6d8c553c22ef495352d850628970c89863293a2145903bd4b26e51c676195f4bc98517d6346914328e11724a4bd4b28e50cdb1de44ad20bf53c878ef29698826e3d88d13942d7d0a39b6645a514b272ce98d06daa6c28759a50bf36ca958418aa59371a65dc7d8b921617752c5a9474c575)
(k 9 19 0xa4a994334ca592321e1322248990f2d452ca19e210f3bc58d0b16e32e58c43ca3b4a4bc10f2ce6994b25ebe9536240b125e87ab654db11371f634d6110b1de1de8d8fb1a656862cc31d636c62cd30fa59d390459f6a18ca28610b1de209c10ca4284bc6d9432148907da863bc42830d43224ad17225e51ca18bda96c483ca21489694c4ac2b4829d4327219e20c699432a42169c897ac250c6991221643c7d92f2645b96a1832a629cbd9522b254cef0bf1de698264ba9531867790b4bc216639312362a46995a33a4c436c2e8ad5a431c66a7e13259cb350cf14f4162ce98516a6b45c8de9912961cd3fcb55d426e2d657cbb8fe2acc396753d7d075b7a29657c69afa35a5dcaf8979772a59116a1fe15f33c892344dc7da16b087795f3c20eb6d41a98504dcce9d6448e99bd614bb857c778d314726f08912beb4a1e8879430721de26c449675f46518a0870d656c3293629c1ac33dc31c334c3bc4799a16711edb97e56c891a533ad091a1f643c33c7b1ad264b50af8d31debe8678d31f6264b50ab15a0d36dcbf12322cad91a37a234c52c5590b119e2241a62245494b23c58c9b8d31d6c596707f15b27e878eb14619a43cb9132d281749cafae68f496128e2965483bd592963adc1286c88ca18623c25e5993213650c1c92f1524485f8c719e34c4c9620d356d0b2d53d17d30a13f2862fda54f40ca0ca2d55b17ee08c299d214704e68cd0ba21456843c214b936c638ea1484114b10a1b4c50a584199ece8ac8a5afa625b519a7348d2c417452d7d19a38652d3d16427a52ca18ef1372ee6785999a30e2fcdb7042bc4599d314690ac9c32b6286fab3a2b226ebeb6a27a27a858ef28632e5dc7d5372145dd1b13f1bd50c7b694895a525)
)
)
)
(br 120
(k 8 15 0x52ca18b49b10979d65acc11321692de58cada5e6d88d9432c669819e46d6b3bc5ad7b0b191b5acd311b2b42f6ac9672ee58ca9a5ec2833cf6a5e50c6696a34a58c19e2cd471de43d1b2164bc51ca9a86baa7a2863345ad7508516ac28c50ed059c7f9469e89ea1eba86798a27a284cd46d6d060bda71434c9504ddd13529e815343cef0cf5b469a7a8daea1a633c5d4a115a62aba27a19e1ee6154f2ba5b4988bf96f4f43bcc5aa64d8a394f1c51af675590ae9753dca3a7a5085658533a4f49515d2a65988b88f2de2bc7d8b896f26616733e3dd4b266ce98d0c133654d591531fe4c4a3a7a6d864cb69825d4b78a5a62778c48d33b45bc324619a93bc518e89893fceb50d35)
(br 118
(k 9 24 0x16d4bc4f4aea1e4d44c49a94727e16a4bd4b2721d68d9170c28598a332e4dab657457c97a9618916e5dd3d2bea98afa7e5ac9a85aa728789ca46678b68b71fa4d42964e49aa1e48ccf2fc4bc5b95321e2a617d43c9c92f52c1925d51b16127234e979d6af99e6284f49c97516b4d42a4c50a317e4b9b732e15f1b43294e8789791b51cc314316e4bc52c5f8598a32ba0a128c41a9657c4e5231a429657d392366199e7f812a649d648c558bf22e21a4d4648b518a8798e09794651c618bf52cef13908516e5a8978a195b28e146a59715d452d3d2ba7f82be28454a5e5aa2616d0654f49c93f43c142baa9604a97629667aea649de6684d57521a26a3f44f4acb4a1facb9671949f854c9994f46c3129ea5e0b354cae9fa5085d53915b4f57d0b18b33228b9670aea1e67c1792ea1ec8713a7789aa2e7e92f077a6a4f5432854b10f18e5587e9170eb4bc25e4e4a912f3ac5f49798e8797e0a591729e9a93128e50ca12c24e43f4a79395f52336c43c9c8bf0a5aba4e4cf0ba95d2ce878c72725aca19174f466c418bf0584b518aa393905f9753f49c8448b350c8da961fa5ac9c94348c26a5089a98570462abe8b8598a123650ceb061cb78bf52d172d669c52ca1abe18250d473bc694ba85aab609cab6bb95d22e59d3d1fa8793e19f29e8b9b71352b24f42d459a72c882dc639b659c286ba98d2ba66abe2ce5d466b0e13943c50c9c8c759c43ccd1b63ad2304d8b315d33d170a1192778eb52d530cd2c24e49a95919e0855d48693504ca6a584868cac8866c3a895312314d297504f87f16eba8c554d170a39f5574575592da778ac8784c889554cae9594d50f0a394b314cf28404d99e1e87e8eb262508509524e4c55f4691391460a59532863babec38c701467796b284fd15a50c6951b51c6942d45093354cae854d1b4f50f30cd3)
(br 117
(br 100
(k 7 13 0xb0b6a3ca6b5a52e22d41876b4e2aa618b3dc6d95f296b08a98a996ebb9716141475a52f1432cc51cb88ef0a3ad21ec9997e6284bc25a9ec2ada159182429610b49822eeb083d29791b21421f0898252b4a0d28c12bc3fd8b26c37e5f52f073304b32d41de9799d09f25ebb9536153d0a581fd471b61b62dd536d454c3dd4b614fd12aae816e64d471375dd5d2be53c2e5531662ee3bc5b55350d35)
(k 9 21 0x296518315a51f68d8b7a86a3826a50c6718277abe10d26abba1e1462b256c5796f4949a9bb4dc53c4dcc58f730e58c51d6f26a43c17e58c8d53d250c99ee28d4b0f70af316928a3a96435610b7a4a4d4a995f21e9c85b49a9ee53d4348c182b48368ca2845a4c89772a6195850978b72845396a1461526185b2463122fc9189b92353c9e8698c5050ac65f85088b18a12ab22de3669fa8e21e1466cc60a6e34d5b6940b7246b481ecd3ab2b1a6e1a637a5bd594e42465fa7e0d326e4cab60d318b5bc9bab256c9fa8e1521523da961e80a10f54f2724f4b09472b2d2bda0ada8e43cb794f34c53cef3121f643d6d0be8a127a2285086a315ed034ce683d9d1314a1112ac8beac229eb6b7a36834c4fd6315911a5c4a3a6e2b25b49ca1e2b258cb8a46d294b0d30352343284bca3977694890652a4b6b221724bc7798918a5b5692141ec4fc992f228e28c56ca916e508548a3142304a72d5250bb90f17766c5b52316329633658d3f0518c352c69a8e2da9184f4acaee48d37784152a593707ba6ea38ff14738228eb6a46e682469b97753cad848d3751d7d05faee30cdd9232f2b4a4aae848cc2a7e03d2b62fcb51a510a628ac953336645854e42e25dd4f33e64434c62ab256d2543416a694b89631a526460ab25b452d4f28e2ee1472eea58bf5f55d0435592da53cafb2229ed28af94b5f4304b54e53533c2d2a98cbae213312f21eb1ab21a5195612e229e306564bf24650c65cc2a96b4a4a062b76b4844ac234a9c8584ad9972d2a586994b4cc56c50971246a39394957d1b5123272c294363407b17e638f753ca58ff069caf92e3dd3943d0d0bc9422be3dd850a590f1ec58cc39476242fca5ad228e61a4a14f0ef17e48c69a8e30d25262beaba0a12dc56c6155343c142548ef2866d45f98552c51cbe9a69e89c95f1fa50cc48b795f64409d53ccbaba29eb196f2be4f453cc88b34e57d4d4db)
)
(br 105
(k 8 17 0x30451d2514750c6147d97d24626a21c5ad6716e15f3c266cc8a6aa98bea72879471391625848582469a89518aa7943296518a392330a4e4a194b705173f44dc57d4729e17d2b2a79532be266a5a721f657cd4a862c24e4192ba97d07d5535d4bea6a5c42c56d3045b48797d2ea2eaa58c726e51d5b1712ea30e18757d4b28631c8787d5752fa3154730d313f451c724dd99f1532faba8a397556c296a996b29ec28a994f4c4fd15b08561561236ae8284588c8aa62e575334234d297d14b2b654c564b5b0a2b6d2a362eab08bea72296a1a7a15d2de36c52ca1abe2d626eae94b51cc319f26e31ccf15f19e4dc97494ef08f15227a52ca193e13ea383995625c18529e9a94250c4ba2e1824486356f13727a584a9a7252ccf08909669451ca794634a2ccfb0a5a4a6782864c89c946508dd8b35f4b10ba9bd162304a16243f4a18679927845bcbaa1e21ee19cd059a6a575231b1266a5867b22a99b65dcf7)
(br 103
(k 7 12 0x4bc5bac628c2fe9aaa62e44d4b343c2729a8b748c4d4c916932e42c5a4ba96e15f4fca59474940b743c6396921692aba3144bc7b8c708790a5d4b724a3150d13d28e42d353ec564bf9530fb192d285688515912f18ea99921958513729628d7509b93f28e18ca5b2613f2969b89717e5182969b8fe14727a7d98e28cc34942d6638fb2be5bc30cafa9633e2fd394d4ef)
(br 109
(k 9 19 0x2ce50a660a5625691692e2574ba94b27a1692664e49eb124bca996e2ba614d29522725acb794b2ba2c627260b121825886ecbca72a98b34d50f0b4a862dc284b194b2fa9a8bc98533ea995d48c4f4cb8a19234d4c90cba86584a99590c490b5a4b19610b73065645a5611592c2b1b4a13131c979b121ebaa7a1892c2b48674c49615a425e5bd432c29eb4a7158d0b72a652c9e997614628b08afab214a4fd911632d631c24618d4316e315592843123fc97a864fc59d4b5a52509f9591a752c4fd47494b08c957427a5fcaf8ff28e48c31d43284142528b3262c88639929a9f656c306a58112d29853ec52d0f17eb485d54b2d2be89790f3241825093f0f710eb489f94b2b24f4182224a55a4fb0a7ab24f42d27ba96878b493927a52cac9a728e5fa4a0f727e4f4be9474955d14b28629657c9c95316ec28ae9f52ea296be8beabe29ed294330450d3109ea8664a6a7787b8853263ec5f831252b6a17f3dc57d674943e6afb0a29e5fcc3887b4e2d2305890cd112324c290aae845c7b07b1ee3bd7d12357cc4ac2a585f4c495f59c5f8a725e2fa1836d4c515f6154f4c43bca78af94b31256c85ac2998b397d2e22c67b8ef16b30612330a4c4b3a1e52c7d8c95c4c4a9e17d53c53d891922155d0c357d3507d491a62ba95d13a26ad28c496f246694afafa13a57464d3525e648d28c9b3a192aead2a3864cad95d3bc6392f21e15d37a778b34d41a17d57531a6f498830a7b94f68c52d89574a10f729e0d196f2cec28b35d5352b64c59110f061cb3a5ee09b13765858521a30ac6ad2a98779472e22c65bcaf8b7a461ee57ca38c75c5351750d242ca9ac234a494a58c95a5431a11a528456d910bf246b08918b194653d7d4e4fd)
(k 6 11 0x11eda99d2625845a4b09530b092f4dc5f90f6953d14b21e4dcb886c54b21e5aca9a7aba887ada182186324fd57453c9e85d4ae98642c29485b260a50eeac8c5a9eb4a6e0b4a5e9b94752c2b2509792fc24cd48b14fd25)
)
)
)
)
)
)
)
)
)
(br 146
(br 100
(k 9 29 0x5d94b2361fc1830cdb065ecbba8e30abf8ff48c599872fc33ea38bb8fb30ec194643c9a83665dd7b51d372b64bc26a66c5eda1574c8a7a5a416e5b5230dab663bd3727a17e9a90f19b3264dc979a31774d49e8d297126ac1ade0835bd1b2b616f1de9b95b336b4ab2062aeeaca860aea1e56467aee61c7781465fcbf0c9aee5fccf574c897d2de1de28d5951c28c64c24cb351d3706cca18fd5dd694bd4b3ac858af94b28616927aac92f1834fc09f25eb4abea18978cf52cbb16918750d0b334564a194b16927e578978c514618a3d85f8ae97d52d471590f656ca392e759a206110a4f8cf12e29617b3365b4bc987574b784dca352d470b794b21eaca467590b34c0c6758ef19a34c3ec64cb79d6ae83ac5293e1913ac1a6ae9463f48d25ea3812a5195f0ba2dd5d4f4a18ac95d09ba8e1ec4f8e4a5e758a395f3bc69a967083ec8d8eb51cb490f1b334a6f4b4a7e1d656c8793f28e2d2a5a5e2be50c9a95b42cdb)
(br 80
(k 9 18 0x51d4b26e3fc52ccd92f1fe50d693264fc85831d5928e52c28e9b8d1a965186393f28e4995f1590bb52cc333c0599ee65d8b62443ccface68c31268d4b18b4fc62d3d57c3129f862c58a7ee19351c34e49e97513f2fccfaba09194b70cba99f2f2ae93d51c2724fd0f56c51c2861a4f717e48c6b25e25ed1ab26d84f50f10f3dc28652c08d471b6618cf94b33c4b9de698ac864d59694a58244ac97eae89c89c94b43c8d8bd9fe1ed5b060cbba1e3fc5f5594e4a181465dc5baba564f751c1fa43cf752d2301ecb7a967b94725e3fc51cb72cc2ee27dbd2f22fa0c53927a529c2030cdb5fcbd96f26e34a312b783694b5fc3dccf8db37abca8e1a533648c6da8e2f29f939296c1851c9b90f2fc9e95b19e1f4c5aeeae97d0e09910d45ddbd13a191382b790f272d28918bb85b376a589d1776955d5641f648d6f05e46dcf7306cd9591593ead298751d5d26643c97887ab64fca1ada1de4fc2dd3d03d98aa5856caeb125f4db5a4eb)
(br 70
(k 9 21 0x7f830c4989727e29651a6e6784bcac8c11868787792f52c575470bf97b574a593f19712e29d0f1fe9181869bade1375656913d062aee9b8a35749f94719714e2ba51c97a6ea582a452c991466197e0d2ab2ae9352725a49f8ae96952d2333ceb21615f4dcc893f15f3ee43d5928651c26e33d5928ea589b8a5ad24fcbf3345aca394315f2966c4cf12e15d26e0d6314cf51c5bc5f97b29650d2321e7590b34c1de48c9b9a643c859fa3423ac858236ae93f2964882ee4393517952c9f93d17eae9d6678b8b627d85a4a3296053a86574c5a462ee28e52d23146679d624650ca59872d659cd306d334f7017e8057709aa9618b326b3b5af08cd6842fc89033caf8ef26af0a96695a9574d88ad93515d57cc19672969c8694c39350ef16739ad693f6855d2721b58915f2d6c88d29395f43dac88382bb92f37e51d6f17d4e5a50bb9bf2f29b947575590eb21e2be5bcef0979233ac8d8539373bd4b0c5abe17ebba7e246a1ad2728598d3043d6f2d2ac86256952c48c8794b0a326e52d69574f714b46c4ccaf86986d2f624460aba6c4fb2166a8668b134a123126758bb9ee57c778e087f8ef1fa3ade151c51d3734a3069caba6443dcafafa19a34a704c8a8e224d09435b43549c813962cbe937695c1764449a116f64559017ebb97b1371fe3dcb32b651aba0a36957d4f4e1)
(k 9 19 0xb685b53f57c2ee4fd5f52c047a6a59c295c15bd3723650c3dca384dce1082bb97952c26e46ceb1de14b66d9333e26e43c7b8d15dd390de9930c33acbbade3ba9cb4aac8af95b15b2be1d691ada09195b7041865dd37052d2ade26e5dcb8aeaac8cf97706797f6c4bbabe724ad82b6e09b733ee4ab2a5842d0f28e56443d5f10f2be59d4b4f41ee9199f2ee0ef52d5f2da565395f414e4bce50e5162628d51ee0c58ff19edfad677862843c4dccf246629d63f426c26ce53ec6a8979b6097b126d9232ee354f7038661a6e3dd2f3bd4b0999f625c918ff04d8db1a23550f0bf8bfb2e619dea5abe0eb1f6628d52be3bc7b8c487e8f75dcaf8ef0e54dd4b57457c19e9b96752d5b07b8e55ac70cdb1fe48cb89771231b6b38c5833cc55dc77a961fe3ec48cc58cf774e18ef1b6af8cb9371fa5b55b4fc61cb39592960af98965cc38dfa6e4d81495b2be85842da32dce51a225e7b89794b16e5eceb16b2de087b3e619c357c9f94b15f2de5fc5fab277a7a0e51ee355772fe4bc7789f86d96f3ec1b6db96f14a77abe2ee65cb386d9ee48d4b50d69)
)
)
)
(br 154
(k 9 18 0x574618634878c95bcae9de2ba5bced0778db1ee1de78ab261cbe97b17d5d53d1312fa3dc5bc8b9131ee9ba8e31667cc48394c31c236cc99fe18936c5f4e13dc5f4bd933146698644c283c4c890e2754b5dc1b68789d1debf8d18e8afe316e08c19c134652d915bc1af744bb8e8b36644f159d591c15b43943bca10b10b3b62df9a72ee5fd7d0eb6440d990e6199b684bbaea31610e316e88e19b75fcf1068da721cbf89d64462da55655f17f0de98b7e4f68326bbace5d436c5bcc35fc51ba2789a557416d2b2df8a5b525fd5f21617e6a4645671421ca2eaa58af0bb5ec25d3323c60cac88f29665cb3b267fab69c86d8c5abe74cc983acd317964cbb8648971427d95f57457d330e10cd9b60f469afa0ef30c6d866cdb1a65dd7d5d41de3dc75afa6f5712ba22e57c1ee5fcb3aba336ba8d4afa6d8ae97517e28c684bc95d36ced0d0aba709421d63bc62caf92315f3ac9f15f13a17e75aee648af8a39372de57ceb0619171de2255d3948d52c0cf98b5f4af9b63ac62cf71de56d4b2ba9c9fa0f72de78821eae9e2b58898f72fec88678f70c143d75056c98aea728e11ee0cf2be5750f1232667b830c59830d7716648ccf1b68788797b19e8b8f75d4f110f26e33cc8b123f419e8791315d3866c4999ee05f9eeae9912e27e91aa585d47d9ca384b88f72d62ba13719eae96f2967b91aa39aa0ed3c42ce6d8e13dc778789d62ee69834a7f8a522e5d5772ce998999751975bc4c4ef1870d34cc98a2eaf8bc99f1b66243846a8d31b67b8fb0e51b67f86999109d1b67f8eb1871d67797157c3dcaf9712ea5e464ab2a585bd5f51d43)
(br 182
(k 8 18 0xafb428d8c127228e342a0b5a43451c9f82845496751ca0a360e1724aca72159352584b88196942362dc6490a26450aba1c53ea27edab0e48c4fcb3a1ede8deaea21e4fcacb4276828cb491734aa18d294718e1ba31d6928243c3ed3f1a233c34a679da979750de9d65d53943434a3bd5d2be5bc9f9431a127245ca38971753bc7d867d473acd33f4c50a32b251c4c8c109f98243c9894157418b2fe61ccd9baae88785858b10f6dd5d4fc5dca3ad25d451d2f08d2ce9989f89fb4a61cb49671a11621362c444aeaaea821612d2264dd11a0c74cd411a6565433dc51c3667b8698fb18e6e88d069a8e16b166698f72d2225a550446d59574a19c206690b246678b39832fe638b488d3dd3f0cd282989753c443cad95f28e28e7d90b09fac21a56dcd0aba5d41562eca191227569141644f73f4d5)
(br 158
(k 9 22 0x3c47786da36b485dc56aba5a4c90ef22e36cb496b5041d636cafad25652f2722de3247896910f13f16e5ec8dad657c57c9bb122d6224ec977564b488b90f1dea083bc6da82324b4ac2412624ac9614e55d0609131b32b6b58d9a72d48ad8d79772d6ae9395642de51d1b0c34bc5fcc597b116505435a5e90624c59b61f62dce15a49ca1a0ef1866d9171923dc34a624b4aba6c45dcad96b5046955946c16667c759315a4aca5e4e5850698db304619472be4e4182e8b1218232450ab21597a4075a869790b10af4b22625691695842363c4648e1574b4939615c52542ee824a09b15a4b08b48bdac2aeb6a0db3c425e46dd1694648afad2504a582166091b3c42ee334609e2d0961161342a08b08c132458460872ae8304552d228e7ba1a1e2574204c9344724c282d657d853c443569216d081de43d1b57497943504855d446c325590d99de3ad6910d147322b494162428e25e2dc6091b3ac51cc49deb490a2fa3222fc708c92fa869415843bc9f9611da4c87857d4e4624988cf8d1abeb493f0c92d2385592961412d2ad8b48e15651b17d4e5851c117d25e4e5593122fa4dd61100bd22be304c6b8210aacad21595a4beb0ae2850c2b4e11313bc6d875a96b489f94b1777a561077864a86b4ab2da8c58a590b25e67ce89de25e3bca09691eec28a09daba94a1394dc6ec569372c2a588d96716e564a5a1e3121f62fce10ba96277830cfb17e186778ada163662b55f4bc28e64d2f15d42cb70bba160be618e11b32b26d8d990a2ce5dc7791752d435a430cc18be95f1a608f146679867787797d0d357c9fa162168985eca90cf2b6778d346c3fc77ad619e214778ad0778ad5d55b26226e15aafad259c9f830cef5652f021456ad2af82b42311646c77ab22cd433c4e5)
(br 134
(k 8 17 0x1892de5ecb5ac22eeb885a475abe5ed4126e12f0ff3dc624eb584a08ed4fc5e53905a4f72be48c8bac22bea093707b92358487a7e6a84fc9cac2e28224dd15f5a46ed431c2ac833c5f8eb1ee6e8b795f25ea587a4c4ac26c5691695c49b8b493f4c42eea587d94b36c678f71da4fc22e4fcb4989584b70c494b3dc34ce1355410e49ba284354b8ad26343266e8c92d29fab22820d29eea0ac239aaca72c285dd4312f286b4b6a0e11d6da9390a096936cc5051c7ba8257cadac219f51caf95b5a43dc978db5bc9cb4a0adb4a5bc9c9b666afa0fd16e4bcfb05096917e7e8c51fea59590979f618a7fa861475a4f7087ad2429390a19fa2863f5690a1ad27b816b2ee7ba8e57c9b95b5a5a535450cb09393b575)
(br 174
(br 106
(k 9 18 0x1e23759318628cfb05bd8d386b59a667c1ba65c5a4e11e2b597543c1ba634d32fe5d4f70b395f36c9b8cf1233267b812648c5899e8791322e36c7b8d33c44dc8b8e11a63dcdd08d9f526e678d322e3dc8d52c11a48ce51ba36d310cf17e04992319eb5a1678851a362b26e8fd0afab242c3949197e0b32467899e7d85b8859b32465f8d9ab618e6e848c2ea16789b60bf1165b8919770bf1165dc8d3f4f74fc3527d8af16e45c6783f5a53dc3ec09b946709ee2ce69b3e0f71f4698891320fa7098e2ce52c5f8cf5ecdd0598ac99f59c564b73ec8b8cf0bf97716e61d231230cfa462acac916c99eeb497551c0b30d4e11322241e2c19f621e51c2d6878dda7e7d8991e245cdb0cd33c7646d83e93236e224e13dc244ec8f11122643523dcdb1321a6788ecb123146a4e125422443c45ce695f34ce10e13dc5d0cf26e36cc484fc879e23dc70ad658b0a0b74fc43d670fb51c8b8684634951d1224fd16e2c4f708d9a6264dd1e221e0d2aee6f5b73dc11b7242dd615dcd3385b50c715f29659d0f22e2e22644d8551fa2c4f7087899684f15d541)
(br 114
(k 8 17 0xc39771d66e9891b317e5dd6908d1baa3859cfb27e13f6ec599d11126e89f8db69427e7dac217f1b6d69672eeb49a916956433c5f8db073126b49e22be988bf8b39e22fe564314af8b39d3306c49a33c50f0e89bb43c599ba2b262cb395f2eeb4a968d85682de5dd230c533e8b8ff0b7ba2afab20d29f9322a426e59cad95f30e18342c77a7e63863b3e2ee6257b3c4694bd91a9c857cdb1d63bc6fc778fb16e64c162224bf19345d9f04497ebba8e0fb1dea3a6e18b2144488112331c17e3acb15dd3f2621de08b0922dceb1a534c8b8ef51c3bd3102fceb1de3ed474dc9c93f234fd)
(k 9 20 0x4fc77b0aa087b969141614dd16951c0ff2c2a393707fa6eac82eeb095f1529fb0a306a59ba608e49b315b2ee28ec5b0644cac86da821da2824a8d99f73523b2a09b627e5f91315f59c988bf8af8d359cbb8af9895a54b2b2c2a361d91e26d8e113709b89b6253f2be564b089f8684c4a821dcbf92a336625e51c107b90ab39832fe4fd59614dd4e417f352a38b7374cf9372b22b23b4254de9312b28db0a051cdd2d2d292a52d6108796f26e4fcaf9593753971433e342bb97f52c9c84fda17d4989690e138a794c9045d8316b28e62c9c9ee21e60caf9691712d267cc595f2d6a08af8fb2465c4c48a09bf312cf8a08fb246c5a8e15f5053936c28436cb89771eea08504f74dc9c9a64ab4a7e8ac9f51125843b2d48d485fcb3224faa822e24fc8d1e95a4fd3343741b767cd998b51c5a4b89774fcfd1712d2584ac97746db51411413741b69f8348850c928c28c684d49692ee30c3151cdd15f28eac822c87afe60cb09770c597760c65d13614794b09d9695411410a3324788d30ff18538a8787b374b4a968d8488a937a7141b68793f28213f26ec49852bef28c293f1da38478ab226e57cacb8a6ea7216717f2e251cb399f36d410eb0a399f1b44a9b6296d0b9a3a24e4bbb0a28230a56ca38c4a82214db6943bcb381166954716e5f877a9675869cef1a5504859b66485f8639410bf282c594b33e51cdb2eeb49fa628fa9411f51d934267c57c918894c54136c2463bd41694684a58342ec9b6a099a0991526d85932424657d4729610f314f10b595f2ce32e69a1e4dc7788d99ea086295f04ddd72fe28c679222248d8ef505390ef0f643c3053704e4c5167684b8a1e21e9b8ef504853b575)
)
)
(k 9 24 0x31627c13e67db13a266cdea9613e9b95b2ee3125c4ad822cb398b6c43dc778eb1aa36d890db1de3ad7152c9bad228419752d694c49c8b48504a59ad2842a4bf30c6486dc60dd133e4cd31060cd1b666a55f37a5c462d672dea588b9415845a4989832e2ad866d5f2ce5ac2822ad17142d69710a596f57d2f18aa1850491b3e6a452d8b0c51415c5bd2dea39b61473162e252d411472961a4d68d9a82b09b67b843c598ef50428252d5f2b6282a3a622827b9a629661431c46c7e92f2eea58d88c12b22c23bd7151c565433245dc4ab22342314698c1286788a39870cf5dc3bd370d08d319e7658510f1a65c49b8cd5dd5f2d625eb3a824e4ed1a20150c125444ad229657cb0971504d50afa62264b59371472962ec236a391717e4dca590f1de448919372056915f1a650c5dc136348813fc4bcdb4e4ed395750cf9610a596213128e669411d6528e15a416152d4128ee4b6a4e43665dcb4ab657cb09396941fa684d49da0a3a4669cdb1612b25c4ed1e24e4c53fa345750584979712d2161724b494a6d8ed1a62c25a4e152d85045c7788b8a313a62c5f8eb1173bd692ea0d345c6dac27ea960972c226e0c32fc2f652c6b67c62ad2758d33163bcfd51cac9cabe8dd)
)
)
)
)
)
)
)
(br 192
(br 87
(br 110
(k 8 17 0x1891892c26948527206993228c13e4d9822b2584b70b750c564fb694950f693914a585a563436827e695432646d42683d9125b8f104938430c759825a85ec1fc0e9a64c8d29521671164c8a350c0d21042c9325b9ca1670cda6e645594e45dd1b1b352d854f434ac298913f2dcac8ac8b514a2545498909530451a7207b9125a8182294b72c2d284e4cd8c3224b5635434344f49f8a914b27e53cbba362d6b08c18708c9052db538a649891664296146cc50a93955d)
(br 120
(k 7 15 0xbb841214134c11321945742643a88546d7515a30a5eca39594bca181a550c691822c4699b64a833ca1a5e5ac4c96a12f132a183e8852b4e54f4574b789b96d33c598950a387536c698e527a0a336c28ce51a64f54b50d35)
(br 114
(k 9 21 0x32259cde95b0a5b7a2ee64c9f84491a11253ca594709b264b56b5610c30a18ca2d4479121c24e44e44484bceb24667d6f34246848c978cf2ee4484c8918d32248d69411e448b11325ab5aac846860ce18234af82a5dd4b0ef4e5915659d0d33121592342290a0b5bea208151b43484bd43296564bb81bd5920d645bd14b27e50c8d15a449cd172b4836c6990a2b4928698ada162b492af6644216978149f5494b091224a3484bd4324a588569c21e93ba6252f143264624ad0e096b2c2565a50f49b50d2d28dfb82b4a4a2969c8b0969272e68ca1f536a368a502913a4e4b109b21634c8916e21650c34c9b0ca4c96a9e84e4a5ac217752cceab23225acd28dfab2b484fc6996a5bc5ad6704bd25564d699b5a46cd4b4f58519d0b51a65a5616341726254b26e0db1dea596205c8892de3ad2556c1a6ad93221e36c679471dea5a7a13713725e758ef0ff3064bc478b75bc3850f1c133a0da628235bb38a64c895a52556435a4dcc396714b29eb4a4a2dd6119133a2245bdbd3260eb34cc1a9e14f2cebb95f1b648d4b1ad34a52d3d4e57d01ed4725e57d4b15b1d63bc9b94b4e43a24bc89342315590db92f272ad9472961f652c87ace9eaea0ff1d648ca78afa86b785488d34234aac975033c77aee4dd596f4be93d15911704e96246b3a2d49ea86a5831d590af88d64415f3aca599f645596742ce6994b5f45aa729a8978ef064d3725e32610d235a49a8c18b092564c9a9854e54f2ea2de59c92877ad25d4b0a860eb2ceb49752624949a8be8708eb5a4db1dea39fa08d4dc7d93d1cd16262437aa59371891944683fe1321e53cf390b10b4dd930d9a6e274b70cba1e2ee778366d099f32e64c5caee57c85a6edd877ad6be985041034c75704312328452142083d88531436a7046290a6248d2c42c819462b823489b912b4a4a3264dcb49830989a64684485a57918a758f39b63bd473f55d)
(br 119
(k 9 17 0x324428c136c324878bf334708668618c11431a63ec758e12343ec656949509cab651d7511b27217746c9cab252d850bc8d63ec5f4a30eb30c2964798b14b27a15f29ccba7e7d8af94325c5a450ca396255829660cfb61ca39792fcdb1592fa2945898a09b90f1ec3d31c5b49e94f2b207d13f744da9b313f6b537296468a795910b2be9b9432964b8bc96908e28cbf33415a618429d625cd34941821eeba9922544683047593e624698a58759c234d7d16d17e2966d8c518e3ac69ad292aba16d2f26d9312ee5ac8b8c98758c915634d5f0c18c51a6be95d5a54715d19212e698c98b73ad3716d24a5f4628cd4e46a49283ed7534c15a264528755d4c950cfd0d314a2be758c116b2fe3f452caca1e162558a59f619321e4c8ad1fa33657ceb11725c989a6c88c518e24a2dc5b4a18ca4e4e10c9a9e57ca394b0971d64c4d318a31c294759393857d036d473f4304988eb2eea190b32416b2623ec872f24dc4c517192698c123535)
(br 109
(k 8 18 0x286ce96d16242c9916e30657ca3848d4730c584aca5e42d2519a091a9e5d56d26a2462667d97f584ad9fa1622550d17216d1333821eda54944e452a6a4f42be48cbf1a612f61d0f3ac1365750f1592c251cd2a467b8a387ba4634c53c53c3b95f6950f1467e8b095914b4f450d351fa7d8ca16708d8b334c91a8e4bc64c8d92f52c19ea79594e52519a07d53c64c97a96868a596b2b61f6baa7a13d0de1d65c8b343c3dc5c95634c7503ed612b25d4a59390fd4343ac70a7a5f87d96652864cd896b53c34c5c8bf4e49e94b4d57d0c12c22861a4619891723853d1fa25e52cac93f2ba4f5850428a39fa3349e9121fa6094a27e53ca194b24634c4f48792f10f52c65d3f3ec29697858b127b8fd4956918535a46c5b4a1a5e384858b08a50c29612954f12f51cfd11b1faae8ba87e8c12950d0f72da3047590b4d4c9)
(k 9 23 0xbd8a51a514ab08b6aea12f2d4baa860b510a2349b3045d44f8215611825a96e099a8e5f82fd4728c28e615694bc5b5433f457ca794321e9a89797d0eb2d25b45b9f611aae8b126a0c293d4bceb0978c53ac9f96e64830aa593f4bca78fd0c28b6a4a1469ea5e7597e2f62d451830aa596f5652f051a5e57ceb1fa15d4947e94351cc316d2ba3ac9c85f8bb8bf5649f8aca729b85b45197e574a1a8e1d65ba4617e30c978978c912328e5f9fa16a5b98e18a4944bcfb46c17e4fcb694f2b62fa6281595dcc32cea596b2be2949f9f6928a58ac9a52da92a1a3f463a1e45c1831f69f94b4bca18bb85684dab29c94727e50c2d4c74942b29b93f5740eb2965197e23c5d8b718e9e89283d15a5f4518b72862d5353fc18e5f8c32865a49f94f2ba05f98ead8fb2865753d42ce114311a2e42ccfd0fd5749a8bf0919562d41791acb38b315d2b47d851cb58b548c8f06911a2145a94692848cb58b4946a39fa2729e97e14a1d651c4d5431667e856a7a649c27b84949c95d2fc5d8b709185bab29296927263428e91ada26e5a45ba7a574f707e9ee4e5172360f70fc6191b2ba27c7ea1e143146494c72ba30d0b3345dc2dcb69892faba80fb624a914620cb6b262ee61851d6d18691a4a2d4528c50af88d16a9c8a79594950d0628beababb9472da53cb7826cbb8c5564a7a729a99e15f2d646c91a9e2b69c82fca18b33f43f44293d4e427ac2a362dd170494bf4dc9c8b31394f50b1232be43453c21c3585f8cf17251a8e928ad99314728cfd06946493d5f459a8e43c2fd5f46ca18468952dceb13726a49442cb30fd24a759433ecd3)
)
)
)
)
)
(br 73
(br 146
(br 109
(k 8 15 0x1470fb28ed688794b1635652f12f27257ca194730c858978679a61ca3f4bf0b913d2b64fc8f14b2b6564565915e43dc5fa1a59d0f0b6a7e33cfb1944bc42c3048687d26c33c5c98a1d6778b343c42c758971de3dc608cf34c51c678b32fc3264bd4b27a7d8184184b91121ca588c143c27ac98cf10b304fb1a119e25cbf0a57d14f17e3bc678624bc9674e4ba93d0c4a7e4d55d042d895b54f077a9e34c6192f27aaca1e27a57469ca799f28e59c7b10f1724fc9e8a32c46192f52c0fd34c7f8ef1dcc48cf172af8574549591a6878a594328e4fca314b2b2998ae9fa7d9421860c4942878891de3049719e13f6248592f13f3229e94361c39452ca31d6334a70891fa3fc7598e1a63a634c314bf216224e559c16d2e435a5e34c2e4a18d3296c48b13dd69)
(k 9 23 0xb4a3628c6397e08931c598c343c136638c348cff10f27e0a12ec53c508a52c257ca1a160bbab2879861692ba57ca38fd2849f97e669de0c34d443c5a93213f27a8791b2a42d26cc61a6e57cef33c11a42c16a2ec564b095d25d770cb9122e56916661923394609f60c32d233d0f28e13733ca39de698ae9370d35a47d9ee18652c5a9230baaba564ad8f39d312f58cd9869c9798958cb896128e56dcf1471e71634bccd92ec98c99633dc58c574b0aee5c53f4dc0b70b9315770d9ac664d2f4dccdad213e2344489f94b284b509e83ba9656577046a6e3fcbb8a356d0f087ab22c269cac86092f2d274d7752c5dd3f18b51cfb0f70a128c64c5193e30d2333c04c882bbab253cad9b333651c9f9231ca638c98a3a9e56c9b963077a8e6190f16e09b33c878a390f27c4dc87986919a675821e53d0b1fe3ec9f8a39de146758b31b45b415236ac214b27e36aba21e51c2d577565bd19b0fb06d5644fd5d5dcb6b0a2c2564a50b1ab2246312ada721f69e94329623634c7594b51c830bb96753cad82facd875aeeac82ccbc8a97b456ca3585370eb52c4fcb09f634d3315929651c5b9232363bc8584f9a63ec61b1609b34c0f4c70adaf2164ac82ec66aba19ab695923421e53d0b1ee1ec778eb07f9561ec0ee9b98661c85bda518699f626e574d28cd4f4a10bb07a2ba4d57d11a6944f56d0f0aeeac9b1225a1019a8d97e31cff18613f26646cbf3ec2da4e4aea7e294c29de2b62726150f1f669abe14a0f42b23bca32962548d03d8eb2b651828c6d07a638519765087f863a7e2ccb1314e1)
)
(br 126
(k 9 21 0x2942b65dd532862e57515310a56c5b4c299312f18aa39435a413930a508be95b7044bca31855a464a2e26a614648b4a5e7ba9605daea574afa6a30a4d4ae8c4a6218eb4a9e0c333e7dc970c214f6248719728cd38f70f754d4b0c2ab654cbe94b2be9ca1e1851824c4b4a9e52c5395f064cf75a52f0b4a9e4bcaf8a995f52d0f3ec1ccb48a3a3628e4bc51d1b2664b87d90a43c43c6bcd39a3306a794731cbf36c18e1754d553272878618b12a6a3857c8798230ab4a2e2ea0a7a2e518ada3650c970a10855dcbe8a9ab6234b49a52240ae4390f13351c28ebd90f30d313bc5b8be8c92d230a6d858875304919ee698878c90a9abe0a11123149705193e142a9a4614260a2e17517e305350669129ca1e6986247b1864bc0f6a794b0a55f5c104bd4b28650946059b0e878c754cdb3b431c4d89f0a13dc16e57d530b707514a53ca11667b82c6a78d684151d694bc25e4d4b714203aad29798a27ca314f52cc912f3b4146a3953296618a38a395318e698a9abe14ea59b675852c8d843d4b1171ee3269baa666cb5ad22a62a6b096b4e5850669ad69435ab0b6a4e57d09ca4656c3dceb1666156d1e905928464aba0294e29857455f0c934ab19a15e47945e4a11d62cc1b4c95753538443c6d9431de00caa999d6450f28eba96b2c69a8c8a722961deba94731ab095d031c6d8fb18aa798b1de51d5d0d32963ec77ac217e22ea59234e57d0a517d2742a6175852fa0b5953614be8bb0d66d87a448a194721e644e10c290a13426250cbe86b31c6d91258ad211721e25c35912112588a9139264b50778bf11e448a909c97e43ce1234e5)
(br 154
(k 8 15 0x87833d531634f4a38b33c42a6a795f3b461c6085f4db1de384758cd98732261485ada8785dd8d2fa5b55f0698e1322b38608a134a6157905a9da39475aea16729ebe9c130ab1a9607bad6a795f0c29dd694674674c2b828444cdbd6443b5e15dc36c31c5a8b718d2b489182e8ab205dcef1d6878cfa961de3ac5b97557d91191234f0831cc28759c28796aa9a7216e312768e11e20b552c58cc718a2ac598b71c27f8af94f31215952cb195f3fcdb2162ee4cc5b9f6123192294638b338428c608ff16254c599b67b8789313bd43)
(br 174
(k 8 18 0x2e46e89911a5f4e50858f74fcb4953614ba8a593118e5ec38a104714a92145080b2428c72f6e2932132b09ba0448b143cbd95a734c49610a593d1a68789fb1a5ec19b7249ea1e336bd952224dd09893d43cc69e2177166376b3a96be8384890b22e429659c98bca27ee2b760b25849d5a4e503248790a10450838a518d321499374950b598654cb48990ba2d2264850b4a9613e9fb8a3365a422664d0f52c27d3f674b0b0a0ff4f4988324788cb977734cda7a0f13944d95f52d0f5d51b13d13f2be33d6b09f9ba3c4a59da5841d63c53d5d4c1)
(br 114
(k 8 16 0x34c5f83515a9c8a5afa30a5a8f113f1475a47d862c8b9671592a6878ca0bf51c9f9672a6644fb17d2ce43d4b0698c3684c58db0d339a36cb10b09863bcbb912177176449c2b48a393f1fe2dc3eca595b2ce6ecb19532a419e699126e85ec619523bc3bcd30d31de589e28d8584a59593fc1f67fa8e11e8b8698a99e277a8616e15233c759592a68784296910b0db1865494e2b45f9e2152236619f69786c4ff2fa33c75864cad98534a26ca19613fcbd8eb52c3bcd34e53d)
(br 134
(k 8 16 0xaf92e6245acbba7e564a993d0ed0eb1f63dc698951b6374694224b514ac2ac214b27ab0aea608b095a1a65b4a582a65ec9f94f2b69b8ad93f2b25b50f2be678609b67583a8c512a2a42a4a30c22da4285a89522454c5a8952fa609ba1820b72246096a3145f42a4b51feba9da9c86d8e11ee0dd1dad2b1a5b428c7f8fb0a31827b93d2d445cc50919a63fc3fcf719abaa860314af9532b29c96315f4fd0f0c152c43ca7a263fced19a1a52c6a194b3dd2f)
(k 9 19 0xc9142286788624c9875abe48d3909199e9f830cff50ca98584a1b0e695b52d42da878918ef50c9784bcb52662c27590f52c5b4de9cd054cd312a4c8891525aa7221e6d4d39975c57511b27e5842da878978ff23643d4b5d5851c52c232233d396342724bd4f03fc8798a34caf8d29896b54b2e2baafa21e29628c879f61f636c8788d99a7783249b06490a28cef3ac19256937189272d29c217e1de2a50f14276864846d9d2c219d172224a19de3c4608f73340b1a5eb4a861f67790f36c2dc608eb34c1422746686133a8d84e8614e4e1694950cf0b319a4e50f14b21e698c58b319e34c33d393ac33cc48d33ec19e978c13dc2d25b8b48b095b14a9cb4a708678cd2867896a27e3b444cb596916b3225a4b3ab258c67d4b11754d1b16907696e3bc264db56443cb1aa6978758db0684b596373d370e152da50a1644296708d332243cb54e58507d95b0f154d1b17d58c3054b17d1672a67888d94352cb1b621a62a6759672fa2ce4c4f1272cf8c48fe9834e4978858598fb625531535b42a69799758cb394b43c74c272d992f26e42d5319b5b4b39630d352c56d6b615754f44e4a184fa7e16a6d55315327ec282a44489950c2642a98217b13758cb587f96b56c5dcd397d52d3909cab65a58913f1fe16ea38609663ed6105b9fe43c7da361fe1fe4c9891172163ec7f96e1ee2ee7fbd6a1b4a0c1132a18be9592d645d397941431c2b396934ac4818e2a49946d610e115250d3915a5285ac4fcb38cd9dd4dcc8ab2167684b1a9629661c87aa69c866ca5a1e2fc7f93f46d854f4dd)
)
)
)
)
)
)
(br 59
(br 110
(k 8 15 0x32254c9f859cc4a7e54c326d68e551d5d0fb2ba694598174993953d0e55644fcc4a1a0fb4f42b258442aba1b1584b8a1a10a9e89f93d2c24ab0a2da36e9e9590228856141b414a7a5b5612d4c10991c230654c43d4b1b6dd9631c574429651c990e8b12548893942c6744991c2284950b4a96c28c48fb2c22116948448531a5281866987f16e4c889152728bbb0a9e859cbba1e4c4384bda8e0d2b5a2a4d897731272a7abe8a9898876a7edd89fb0a58c30da5087aa69eada8d8a58c2ab23126957d07b8d32646086096a2d6564565a501b4d68c11d45aaa7089422a6b38698beace2a4e54f4704695ad186614c48c55b539)
(br 114
(br 120
(k 7 12 0xba8b32de58d3515a5e4b498d0b194b3fc9f90b056ad277a7a21e07b19e5a45998752c0cf5ecb351c31466a7eae8c186d8d36b42cc698ad5dc2645489b17e34c679869ea3609b96951c31d5b17e0c32f6ad9de1de5ed594f52f)
(br 90
(k 6 10 0x16629caf8ea1f44683f4468212fc3fc9b2a41a629c5f88d0a4b10cf07f8fb18e34c8f2fc53834cbf1667e9121fe43c758c716e10f06d34ccf2cc99)
(br 70
(k 8 19 0xcd17e33d3f0759663ecbda8e09916687a968d8618d3166322588690cf0438b2ac8b12641fe1a64c8cd1641c84158451c6994b0971763ec878d3296ac89b94f296be8cd0d9ab260cbe9a54e45659d0a38d3296f0aba3c233aac8c1ac25755f2241e119ae8841574695790708996b4ceab2d08565b5048c3dbea5acac882ce8a59375f46c4ce95d3424483907b14e2c8ae97d15a349cd5a5250a58bf1171de589a60b10fe34c4c9de4bc8b9867e8ac947342574be8be9ed34a6f4aca722f22ba5f4b13227e82c55950d35)
(br 180
(k 8 23 0x7e87513f28e50c9eb6218e3fc1a83355d27a36c0db2d6c297728e7e814aba4f44106997229c5d21433cad09a08d8db0a55d00a8829e8aa13742c9184e824a9e94b56d0f092ab6919b62163fcc304b98e698ea1b410a62456a7a10a2742fcdb17d3c2644d8abe73420a4a329620650ba7e8a1a4a0cd1a6294328e62b4928dbaf69e87214307d591694bdac21742f6175b16253d0c3312ae829e6da1e48c624ab18626e31cd349459069a4a3f416331c5592e312478a307eabe2a95a05f9fafa93a3ba6d83349d06a2b42e8ca348bb81de36ca190a978a195a5853d1e93ca6c41e92145582a9e97d37a322675c549417d25e5f96b36ca38b32862d65dc8594734cfd2243caa398531a50c3ec698bf19a9e84dcfd2c2ae89e831cbb19a148652c4e1)
(k 9 18 0x9a87e89297937a9a89aa72ba82a47091e2964fcfb13f50d3d0ba8e123ca19b110a17b6f56133424a4289b13a24a4c9755645dcad8328de9cd0bf1fa2a41776b54727e7d9670f5610e10ef1a619e68cb78d333a4c82c65391226c569c21eab29298d052ced4e42c27757725ea1876ad617271547097891aeed99c534e5ad315d4634ee9390c31c26dc3d02ee9c96b674da9bd1e91329287a37a70ab214b36eaf96b1b3286a3aea31a5887ea169a85d4e094b21e479312869eb2208f0fe5f8558fb1f43a89d13929426a42c77a7218e2fc30c2ec8f2ac4ba4a1c23bd1b09c9c142c5f8ef26a11b2fce12b451ca592f3f48906d1de3ec3f49c94a2c83fc6dace70452c87966334b90ba8fd0fd2ea5686a1fa3ba3f4891142083849a8fd2245d19a2be2a824a4797229c7786d9663a82e8fd0d24e9621252c24e47e91b30c858cd0bf3bc5d88d9a615a23c588699323f41a68d99325e25e9b92e2ce3f45f0f6ad8618ff25e1fa4bc4dd393144dc7d8fa75821e4dc7fa4a2ceba9935745dd592d64e52314b21e11e216b3a4a17e43d2f33c65056da513aa393715b0979323f4ce9d6a582ea494e6aee30c52df52643a861cc98d3236a388786187b3147da9708aba2ba16733a64577312a5885a1153d3505f8d3314b3825c6d1fa2c2674eb52d39034c6d11238525211575590f57d)
)
)
)
)
(br 120
(k 8 19 0xa392331c7f8ba8b38a304724661851cb1b0e52d8916322e31d0b0ef54d3536c5d4a9816d284c12626a4c99de1367592322e39651c919533dc59a6a6986498a2ea2d4cd0ff1a636c2666d8d345ced0ba8b33b42543d95310f28e3fd3d1626d8a18d31da618bb8ba85dd854f4852ba678a50c316622e6998a05dd3d25c598cf2622c575182294cd46c57ca182866d8a1304ce8ad93210b33c6696a0c7304bb854cac90a678db216c2860d5b2a650d754f52f)
(br 118
(k 9 20 0xd698913ea39391311d613253d1b175564565393143047e93d2725a83fc54c618a133ceb22e44c8d88d9de0a1192779133340a3614bd850b12265770f799f72cd189981985767c5dd6f1612de558ba96154c9f05d4a1304449de8b8d78b08a33bd4704e57745d4f13919f46ccf14719e45cbf34c22445c678ef1fa22e9a9420a3aa628cef2ac28e7591725e34cbf17d574db52c1a51925d8bf3340a150cc12622eab589715d2ea54c50d4b0d69532865dd75334ef0a106a1a49895b51c2d651ded22e5f82a44c90e2545f98e2dcd3056d392a6b793f2965eccf17534a296a98304a117e6185fa5e6d86d8cf03bdbb29ec28679175d433c448c1694d346c0c499e53d6b3048d8bf25e898384ab1867fabe26654c37a1c232a6a4f4b68e890d5d462853cc55f42cc6985499a384b54e45b45b4568a93123841241a92a0db19a9e8e129452cc52846146256d2ba3285dca50653157d46c54c6d8c516602559116a3257554d3514f57456d3902ccafb1254cdb192a59fa17756cbe96706d8c72b22a55b2ce9e9532be2ee59cc395f4fc5f4aca9697a1e1b63ac638ff17d2ea5bcaf90f1b61d35d4b794b16145d5328e30c638ae8a398e759fa19e53c7fad64fc36c878af99e3fc30cbbab60b55d55327e9c8439390d345c9f8ff50d23)
(br 119
(br 126
(k 8 19 0xba81bc50c50912bb85d4a994250cc12d2698c514a09a87511a4398225c03991e50d5311a609693dc0ea29575334c912510e1465f839852cae96951c51c99ad62da56d7d17d4d4c105f4508caba8c50bab225f5354c49c9a66184d4248752fa2857714314652d470c71471727b8b70a9b0a5b52f17e649d61bb3a24bd750a7224588cf93919153c2f2a78eb28e2d825c53abe1782fd6d26a4e94214a286929475a4274618539396ed7d0b595f53cad8314c8adaa98b6a8e30a54c8b94752c1a65bc99a9e57cad94b14abe87d8929475a5790b6b0a5f4a38c2b4e988a58afaa6ba8b49892a65f40a53ed532256117d2be9cbe61ee14f1ee51d611915b49aaa62da979921432de4cc9893553c30cc4ac24e453d5b15b19a5bcb692526a5d5476dc494a38a79e73a22be53cd39475e4a11bb2b668ca394b5f41ee69ca793554cc9574db)
(k 9 20 0x6083d2ce90a384c48ad182b484b8bf14b2d243cdb1c23346516109920c304a589950c569533241c2334651920942a8978c3172186608e11170619826d869172334708ca172264348eb1c246836c4f9822dc4299d132104c969495030c3e93119443cc956ca389c8beac2a582da7d992a9aea2a65ac7d95912f324304ac91b296b4b0a0294bb1465098629c5b89716927e5f90f14714f2be12f585871ee3dea3a962fc53ca593d43cdb18a17e43cc704bcc4942a590f3ac4dcb79932ee16f2d69bab24fca18ac8d2ac2a78a18c19434fcc2abe03ad6d3154f1335650f3845a425cb1060a6e5eca193d2963c2694be94b51c5bceb30cd30bb93752c67ce19a33261476cd6b34c5bc6995f16b51c5fc5a5772bea598667a4a0a99375d4a59693048d88d0bc95f51c51d4f070d372bea390f0eb19e5dd4b27e0cf52c9f91af08618d30c1a9651c4e90b285cd07588333c5aca39a60c328e36c7da964fc9b942328c29970b11829e95f0c9aee60c6d98952c64c69a9e4fd691753525841b6c989b9a660d4f216bea4aae8a98564ba93d34ca9ade26e5f55d2661c31862ed372be678af8eb02854f4cca595d36c1d631d5d14b2be69851cd31d631c19cbb30ccf1a510a31c9995d38525060897216314638eb1c2878b5abe2bea985f8bc9b634d4b4e45642de699331c2af85dca795f1b54b50d35)
)
(br 117
(k 9 22 0x1c25090f0ca3eca188d0db34c3045b99d32432436c878c9304745390c1624a569429c6d065051d61844c918933a30450cce8c1324a52141666485f95225e34c890698c928c6090625e2b2608da5a8c197d2c60d343c9bab617734ca198952c14ec88b698943ca593754d750baa6e0d0a6e675a53225a47dab252c272d0aa6c284bc9196a2844cc508b31461064cc7b14727e5dcb69633ec53d0f04dd5929e1fca38da20d232fc2de5dcada6e51cc309b09b06448d3fd6d58c584ad9972da61851d6d48c1f6db8992ea1b71ad2328e5b99e14f2dc8792328651c07f3dd4321ea59b60c672c6cccf0a394b5e4509431472de50c9f48c6d85ecad8a351cc334d25039708b4a7b44e9321d45d45b97238426eba97d29e0921d425c518da1631a69bba2ac887ada50811c9c99e34c5b91a0952844e88537a5ed6931443c5b4c911a5a418a30ca106090e35e52d630a5a8e5647f98628e9199e19e6383ea509cd166a39a61471ec619b62da0c3312a39a636c651612b243c3f648d3753c51c699230f721e6da96be8918d330636cc4ad292aba21e1a54f49185a8a50ada6e54cbe9823153909ca9e5845655b27e9299e1692a6a794b1fe2a6879b61f648c6989b959494a993d0d350ce14341a658d4f27a4cc03690630d7729e5bccf1b6a58b6a8e2ee34cc3811a62a9ebeaba0ff1ee43c91ab25f4b196d12354d3913d2725f434a5aab251cae886aa6ba8c913931230c4f9771fe51d434d42d25f428eb492353c649b65fc2465fcb482ea64afea58b497d29e52d7b2b6a39392fc2464cc5bc5ecb793e698c751cc482ccdf89f5bcbfaa653c53c5bc5996929ea985bcd32fec49b67b83666481151c15d2fcb797551d230638f7324a7aa69b853cad9472fc6382d418aa9b0a5b5693242a66256d26e4e4e14bcfd)
(br 123
(k 8 16 0x17d0325691f69793915a9e9852ba1474fcc2a4a4d450cb695d03ed3f39a5f55d0cd4f49c94304f9426955929e9285984e58726ea99a54d5a11250fb2cc3ed3f2d29988696d1823f4a98a7833ca12c451d692a6698b792f28e30a5b43f53553cfb1351872d2a98162b59532845ca9e8785881facf9631929aaa650ca3a461fa3043d8624588894d453c9c9fa2e42ac9b43c3f454d352862c6b79f61531362c4c134c54c5299e1fa50c928b7a8e9198e13d1a6608fd1a51895f46486ccb19f652d3d2941a65ad4f1b32e2a59590fd4e44bc9ca7ac28a38b49611473f426c7da86a58a79a69283d8be9fa51c2855348df30a597d09ab3ea394f17f614b49fa4f45b470843d4b29e6a4b109e94b43c7eb125a525574db)
(k 9 22 0x18524a43ca9a7250cae93f0c91562fc5a8aea4a9e887818956d392b246d0f25e50ca3a4a5742a653c8b97d4e45b9434d49e82d2be9792c25d49a89a97510aae8be94714628e28cc31472c5231432964d4a395d3251716e15b0b316769c97a9658d172fc638c28ab15d2ea5851716f3a64cc639472fd1b0d09b730e624bca6a1714d54f14f26aaf95b2ba5a442cb58b8b1257d3125e33e57cc49532fa9c82ea5a58945c46cbfabe4bca9825d8925ecba96879fa6d858d4f2722b62b45ba6621e459232362d45a49195927a518449230ae95943c5f92328cc70a316a5bc8d9660c743c5f9b67f83f49ea5e0952463d8b32dc2ecc509fa5e24628c4fd5d2b29284fc5289528d3d1474d44bc4cc91a8e7e85852526a0ae9e96a5f8c30478be96d1792d6ba8c55bc998bf0b4933614be8c52da57450c99a6aa798e131296518a3a4a2ce53c5894b24a18cae9827f864ca989898252c4b9fa29657d2543c0a71467e8c152c52d0f4bcdb3ec51ca98308b194b21e4d9826784489299e2fc5b89aa9e43c0a1162a78c308901e92a3154f3ecc7017d4f31cb724642c57ca790b0b32fc438b745c30428451a162c42ea624aea6a5a553272879fa09ba9e51d251374f46149a94310b27a46d252240b12a64dd3528e7e82b2508b54d49b97d2da9c94313728651d2548c16a5f85f8a345cb3384d3)
)
)
)
)
)
)
)
(br 45
(br 110
(k 9 20 0x9f3fca98eb2260f121451d870aa6d4be98a2726b4b084f8a12865ab4a27ec285858d02f6584a366cbba72336422b090b3da4c989694132f68b59696249c90a0c48c4ab658ca5a3615958cbd96b0ff27e43d5b4e45dcc48c49b6b08ac91b2c660ca5947312c58ac9f619b2ee609890b491b51c5dcbf9613fdeb18930e1b67d8ff2dd43694950da9320a12dc1fe7d94b2654305bc4294b3dd17216608284ff2263ad39042c7f98e3dd433c4b503085d26415b1cccb9fe33c9f9471a52eec89e90cf5ed1b1592c254c2a56707f96e34cb34e44fc8b84e4690fe2acff50c236568fb04c9b662c56a8644850ca9b622b4f139454cb793f2b61671b6a984dcad5ac34cd09675dd3914b10f54d1b6153d0c29922a4234878c530a34c6d9131ee18521e5f55934a5b45496e2ee54cc490a2253936a2ce284448c39173142d4b0939635431772d25c42ee1ec890aa194429c92d44a9828683484117d2640f4209ca26ec28a90bd8e16b4be9d12ee18722ea58c18a34fc3844ca8ee281632149e8ad43c758989475eca90eb14b22636d4f2f64c8893941c2d69770a5b0e65ca397b7149513f2eec2a360d7a7a54c7f93f5ac865613055d)
(br 114
(br 120
(k 6 13 0x1fe3bc4d56327e5a4c687f8ef28e9e865c2c433c6d8ba51c5a53f6245ec778d326464c989475d55d1832a61535d44ca8e19e34cbdaee59d3d46c3bc8d95a0b39772d2564ce8615532ceba94e1de5f8ad4f52f)
(br 90
(k 5 9 0xf65485f9a60ed28c758bf33c638328c709d0da5f8d31365883fc7d91e34c2d24e4c73f4890c716619499)
(br 70
(k 7 15 0x27e678eb43c7d8d346c3bc564208212c42c2678d69af4e499048d5d2b25848799e16726e6790f34c43c77abe44859ca58891c234c51ccd082ae9790f0b5a6755968418a678d30cf1a6449cd5a525053daf28e6788b8ce9a69c94317d2b2574c54d43bcfd)
(br 180
(k 8 17 0x18a36c528fd0c28ba67421c704ad946315250d3312ae81e81e8ea7e88f0cd0fd11e28c5f89b1741b67e8cd2864bc08aae99d0ba928c897b4f485048cab21e6d88d8853ac698ea149620db3f4d28c50c51e925e6d8629a54941b634c7e9252c55d1832b234a172ee9b66853d21433cad0858ad13a638bf1de36c9282aa7a3687d1042dcae9250db19a30a928bda7a428a50d32b4390a18698ff1b6b0885b125ed3d1fa29653c3fc75ab6928b230a17d39a674a1b823f462a4a634624e289d1660c5214918ad3f41b63ec778e69f54ddc14955d065362624bd8ad4f41b67e95925e50c3d1a4674ee8ad1773624bc46d4315a9e96114b2fe2be685372ee92842d5f25e2fc418eb0a598328e5f8b336c778918db28651c329a67e9121f6296dd85f8ff2ccb08a795d045c8936c75a9625ea39fa50c3624bc698ad2241d43107206a2b4694f4e1)
(k 9 18 0x27252c34a38469ac21b618b2f6d684caeed28bb9c2112deab2929311da27251c3ca2b5393b4cd8fd3ba4c57501d6aca725ad9d1fa6d4de87455f2d615aa99475d5351351391fa33c66aea1352b2dea4a137564a59613621fe51c9a96b5d45d498b0a6353d0a394b31256425e7d93758434d392869e869875a7233d350b90d223c34c990979892a44e861134624d09778342acad8cf24666a4a13728e52cc4ac23224d5393f5a51611614947693131a28e58cb09c1286296989a54f4aeb9a32892844cb591b2c26255d51cb188b8db067b2648c6da4a16319ec991362436ce1a360ef56c75ac2a58a5a5e26e46c09746c44a1e3f491a96296b0aea077b466f4698c54942255d05dc89494e1162ac892858b6a18b574af96752c64cf698953d350759773065f8bb95644c33c7e8eb30e6992304c889495594e45dc33cad97728c36c778f615b2c651cbb99e3ec708db64c43d6b033d0f56c7d845cd31f6a395d1a553c15d65cbb96743cc399f52d1b0858db574236a3875a96b09fa1a63ac91a7205fa4a4f48799e19e6d8fb4bc650638eb21e52c928a30f63e88593524657c1f6419132466384bcfd26a42cdb12f3348904486b14a1d4c719e314390a595d2743bc6c53515d3f48910420c8992309191225cdb19a1352b4cf1841f644cc7166334778bf0a536c590ef26a4947e95f1b6334690ad09d1a45dc890b227a2ac919171b6296af8f627a859c21352243bc7513a0560cea5b762bab582eeae98733ea58668973129ea3627a6f52f14b0db12351d5d3f4b10a57d)
)
)
)
)
(br 120
(k 8 13 0x18a8d8b52860ff50c6798516b25e50c52d53565750cd0ac96350cdb08d99236cd31532b615933c6d9534bc3dcad12f0d35dcb3a36c2811a42d2f33c6696a10b1de54d2f23615346d4729628e684b3a86baa7a1ee2362b4750ed3124a88799a0a133c7598aae851ca10ba959284f72162a6878c909b22e26e57c5195333ca79de21e76867c58a8e564a994f36c5f4919372cc3bc7d8f716648c1ee34264d3328ecd8b6b1242c57d5336c34ced06d9de3fceb50d35)
(br 118
(k 8 18 0x51d1b26aa5a262262ecb533c558b316e0e119e2ac4c95f3fcbf0ab31c32414b27aba99a33cbb0cf26a384a31560e64ccbf3bc2b2254a991316d2ea9799216127267a9625e3f4a386796e5f9d60532864f51727e3ac50cef19e19e226978fd0b0a5ea597e22e2fcab36c53c5b4a3a362da3369a8eb50c2b29a96d2b63ad3905a91b16ea39350b54e4cf05a99a2dc678eb1b6a9828c0d2a399e2b29c98a08918228e7e8b745c8996abe9a630e53c9f97d18536a5f4694c2a7a33a59caeab25c44fc9eada1af2a6574c19892fa9e9590bb96728cc8a96baa3617b2b69e95f2da5d4a98baa9697854d33064575192a9a6a29eae8574a99b6a59fa1bd0db1c232a6a4f4b6886aea31435eba94f0ca29e62afa9ca1e13528e28c9c94315d2de6b467ca336d1709aaa657436d4f1cf52d0f27e12a4fc9c8c110e43ceb0c71823acff0b519b13e5f53913927e54d6b33d23)
(br 119
(k 9 16 0x2d26d8c719aa18e109f1d645c6d9a60649a6ad9470d194650d4b0644e89f664aa6ba816b25e7d9924dd532b617554d4b16b5a58500e4cf56431cff0c3a9643cdb13751c19327e52d371692965f99e0652b2a58a5a1e5a4db1c251852c9f94f28e2fcdb216296758a396d0bf4fcac9c2998ac861cdb28e3acbb8c73ec55a8628e6247587b96b26e4f4a399e69a4a21e52cb096911a09fad666ccf1fe36c2846da8e064dc32165ad372d22d25f99e27e53ca39b6384a30c9a6e69a4aae8ba97d2ba29eaf9371372be678a794b28e29651c7d852d5d33c7094614f36c62a661472be5bcf399e69a4a14f2de61c2ea609a6314638eb1c2878bbabe2de57c70a962b257c7f4ba8d3316de8c554d3903256f266af84c47598936c70a96a1a6a2ea2861352ea54ca1286608c2ad2698c50c70f71425b8c51472fc32643c3687554c5c85d4a115a1d4468eb3dcd3075334c90a590f32ea99711532de45d5f06f4449d31eea5b166cc3ed4305757526a50aa630aa79820a32a63dd4b28618aa38bf5a40650f64b94229ca38b717e34ceb062a9e574af8d331212ea98be96951d3136cfd)
(br 117
(k 9 20 0x3ec6483518b342624850a38b31b634c679821591824a9633124e4324a18db1a6b096e192194698c88a19925290ad2833cc11431a654c2b96e5a8be9a32c652c33667ab60db624b694354d75066c708c97d4c88db54ca589c977236acb0a1a10fb1b32ee2dd7f0f646d331062ccbf2460f70a92fd4b0b732e61d0f07b48cdb16d1372da79ccb8584b72f26bd7758c2ea2356d1592dd2333c6cc3dca194714727d231b619351c878f766cd3494624bb86d8f61322e4b70ba99e36c5dc5b86d8f6ac96d2843fc53ccf16e468c194b1421ec9b9770d2b498a0878ff46d750c49975dc0873149e96d0d6c990648c17d58c599232dc429c20a152c1a5232d26d85e4cfa8e53c9b9a692aba2ee1823d9970a7a1e54c638ff64c12eac95318a5b89b8678a65dc58cae94b26e1cb62c6298353c6714f51c33c6d98219329e678db28e3d82e2be96d2ee3154f27a2faae9472dd250f71b654caf8c515f51c7fa869a86286ccacafe64ccf24634c6d864ccf1b63d8a98ff1b60ba3dc7f8c527ea18c19b32ee29e708a94940d32fca912e79c7bac25b82fa2c2afa72494cf2860b710e508c736cc14340e13ecb48d346c3857f0c18d3384ba8c914f2a657c28e508a3932698c936c51cb19392fcc71831a62fea39432961925bcb48bfa96a98a199714e5fd230a9985284324b336cf7051d6d2725f85a857ca9ad2c29753245a4638b717e6da5e2a62c47b81ee4387b31c5f8b725e708c54dcfd)
(br 123
(k 9 17 0xd08734b0b4a2d42fd854f4be8d0ada342ae84a86116a2243f885116342639234942465f4c72869a8614a396d3f42d4bf16157448cc29394d492b1617710a4fc5a9692fc2fe5ad774d44ea6616b28450cc91fe2fa1fa5089290d1fa4f4d7818966878284972da28c5982c6d79425b9f66083f49e93554c9782a65098e2e4ac8b343cae8a99cb3364bc70870abaa5b0a16e43ca98a585d2b251d7d0a59532d67eb0a5b42c2564a5947694c2a7a57450cae93329e3063da6152f52d255a44944bca39f62ac50cc921e2dc21e2acb4a4ab6892aba9f8a99bf3362de52d4313517f52c54cb3a86142a39fa0b1afe59ca39faae8cf97f17f2ce51cb199f0fb68c7b13f286286a396292a466d89290f0284b32d43f4a55a416615a461a511a4f5256845a5331250b304d284fd28617d1427e85996e3850f0b69433043042849e94ab49922fa5b49c94719b16251d252ba919b66689182ccfb2465b82cc9197d296508c91f69a99e1fa3421fa2dcfb26e4ccb30a39fa50d6915310f2de15a4612314f5a46794225433c3f4c893943c9196954c224428ae15628cb136cd3)
(k 9 19 0x28d252865a4615532ba4fc14ad096925e9e8c506489ca468b89193924a46c3d8ab31c5b89a852a4a14a62a1e13f1664f4b491e2dc4297e1a530a5ac2d2575313145a4bf43c8b857cb3b2e2ba614295690c2a9e61ca345d4b05fad218524ab4a9697845d4b24657d3905a55f2d68b92f50c1792da614ae9422ce5996943c97aa617e48d473f4db031d3f2964dd2f286061294449472864fc0da295392b28784785297628c28cb31851665b93f4dc4e4a78c716e91a4a5746242e86496a6142ecc999f27e9b85198552d3d04493d146bb8b324650d353fc25e7e93d0b32dca393503d8b32dcc51333060fd25ebb8b7052b464ccc1a8e5188b07b1661472d692a7e5a97e30a694be96d2ba31450d350a995f2d25749894b3f461d2543c5742c64b8c72de146b3a8661c609fe14612e61d4b4bc6241624bd5f2d6625252ba9f8b483f52f1fea586396d18ab789a8fd4cc9fa8e6d9f613f28e52d2525e123494869826789e90f26a28e928a7a8626a0b10fb4d45198e1a9304b753c9c8bf1232728b88ba861171f660931246a39fa085a6e4f4a3a4a2d44d445d4313727a929120c72728793728e14327263a2e2b443cb748c24a4dcbf09a96e2fc5a8a345cb3384d3)
)
)
)
)
)
)
)
(br 146
(br 112
(k 9 16 0x999d121a17e6f49182fc459122dceb0e09e9674a556456448ca5b5a6d4a3ac24fc33658d2335a4fd6d07e9bb216998b313929661d230e4b2262cadac626626648d4727232648d4b13943dbd14b1d62cca39611475b49c93d62437658d591ca4d49c8ac8c748c9eade06128cc98c71764f8d35f452cac93f1b34d4bc96d27a06690d74472ac24d44a8fb2722b67355927ad285dc6184e4bf4dcd290b2a45d89190f10e3dc759a6be8ca14a28e4dcfd0d32b43d8b70639ad0da33559052d7b21ede9892c6ae87b90f5b46849a96d6940da335596457f15918748c2489195b17ede9a50ef52c878878b118642cd3087ada52c9b95d624a30a589f8d62bac49460f42249f95227e5d83690f34cfb16307598e3689b8bf30eae8cd2961663ac5b8f734d3d2840851465f8c33ac2ed3f1a619a5987590f31691828e7589b86148cbf0ad93310a5bcbf3fc4fcef1b42b2e69e53d2844e882ec758d315cad90d1642da2c866a7a57435b08ab2248be9d10cd2f2ae9e51cd5b49e8d2d0848c7f99a3ac6189f2248d)
(k 9 18 0x5f4b898953cb495d0af92e34e57d6752c6392f28e26610e51c9985b99343c5f9b650c2ec9984ccb593e878db30c2fcc50bf31cef0bf17636cff0c714625c624de8b3ac25753f2b20d64fcc4a7a19326660d0f1de28697a961824fc91a8e7d858c8787d86514228e58c6b64421ec293f694be87d8b90d6b484ccb49624bc66d432c62e54b2466d9ee24625c1064fd6316648cfb1933bccf02dd4f1f68794719e28e65c2e54f3dc2b252cc314733cef34c56ca383157714b62427ed99594bd6308794b26e4bd6328c2b2b192f2b652cc30d693528e5b89f1861eeb6a461470e8b123dc978b918650a9613f61c3bcf716e8784fd9b186919b628e5bcb1826c8d19b2fc2fcb90bf27d2305f95b51c58d4f36c619a6758878cd2b211e50c7da7a27a50c8913227ae689a9792867e8a38e09370ef1f63ad4b28eae8a59672ee51d610bf2ce52c91a7206986b088b799d2255906d8ef1a633e6791e1b634cfb13d29636cad8cf59c650638db1f43a89d16f37a36652da510f28e4d47b15a29e51ca592f3f4890db10b1d47f89d164246638cf13a308795bd2de348ad8db18a31c6796214afa17b18e4499f0bb94f28eb38778b32ce2fc7dac221e5ed596f43fc58c7e98e36e67ade12f35a194db19a4286190b34c11ed79432ce2ea33c31c7d983286b78778ad34c3d264564b19a917e59cbc9752c419ebe8c71fa1662b44285ec879836f4428878cad28fd22469852c88ac94b2722b3088598a71b4564e6821272264b115219e07452cc32248d13f2863d29ea1109e90a18833a148f49591042e4538ba4284d059cdb18e1bd0f1a63a84b8a71b43fc6d856ab61de5f8411940c43fc69af6644a791a58836c638d31746693d1646d44f4a794314f57ce68db70436c3d9fa3146915f2ee3bc859430b3a9650c638ef26e7e8678c3234895a4e5)
)
(br 154
(k 9 18 0x879850a7a2e19f29e698b33dc54d0f3c45bc999472be1a6a78c9aba778a795328e30c43cef18e324ed09e99d34a2c6ac88b936788ed15a2de7799e07da1e4dc7bac61f645d5f1de2d6744648c29a55ecd79c553c57c55afa14f14f2c6be8c92be6d8eb14f3bd7106988d312f08c49935f423491992123724d789553d5d03489b29e5d42843d8b136c769823ec29e5c5933ac5bd310a31d63b4728c73063bd7751c7147ac6c4f5a1e3bc599376442965bcbab22bc95d05721a46aa67e86d8b32ee3acaf8d31532461cb33e6ddeb28eaf891aceb788b8ff1592eaafac62ce5ec53c759773dc30c4c8ad1c27f8ef156a5a861c23423b5e52ea1fd705590eb05b54f2b22cea9a1e2fc43d5f1cb0eb6147ba466c4db0ab28625ca98a9a1e63817e8b8f748c1947b9d62ccd314b33d910a78cf8ab3dcaf8d79de6d87799e16d2b2919a514a709421d61591a6ce9bd3948d0f710e1a633c34da91bd5b54f2c61bf52d5f5f539)
(br 114
(k 9 17 0x272152698d7a4652cac90f1e22de1c29c94b21e3ec54c29654cb3a36c48978d2b22ba8978979f659d610fb2b428c3e8d32ce9c943194614428326978db14634c8567452d890891770f670ac217e384ad0fb1721de45cd350d690b1b4a2a408565c699321a6b08439a516626d8946c2a4ad1170a30e61749950c3fc9f97d14367c368c71d69c836c8ba8642c359126e8ad99134e5643bc6986a4a74bc992f618e59c6443bd2f54db112f17451cad9a10694c459aea1523bcad06d90a5ec768d350cf14f4137296c8ac20c726e45c91aa65ad6916324652c1de4dcafa96b08b08d334a48d470bf1a652cb3a72be858463a6e4c4a1b1a0656449b9472fa1632465dd4b4c5753f451c468dd0c19534f4a794b1834fc758b497d33c296878ff06d8fb1c2d9a7e598a593a1ba3125d54b262b189f95f296e8a362b41664dcb1a963141d6918db1a6a381c2a395318953cf49621645c854cc710a36c5990b225690d09311326986854b30c8d3f55d)
(br 186
(k 8 15 0x28ea19851532ce3dc3dc75a9616f31cfb0adaa659cdba1e614db0c716e2144bce889e83d54c2144ab5a3c45b4d28f11534f5852e26d9da1de30c878508951e2a9866d910eb4e47b84dca11e2a98a9b0a9e9a615f51ca19393144bc638a99de2a67899f1872be51c64d2f0ef5dc285531bd272d69713b4cd12331252ca9867c759821c943ca58c946d3d5743067d95f09b2ee9183b47793e30c8b858d7d1853255d04b8c49465fcdb17f3ac51cd34c54b1231cb2ce57c8b8ef35ab097112f04fabe77a62a18192a39d6335370b699f37ae68d99c53922463ec9b8d35859154cfd12321e3041914e452cfd43c898608fd1928b8a18c13fcdb1173343f4b687ea96564a19ee1ee21e29c6386990f3dcdb3ad0d)
(k 9 17 0x50c9c9611613b470862466a7e34c33477ad25dc6e828c788c73fc384fb1a62865a4ad8d33bd1b0fb1ee58460cef3046c4b185ed593ec9b96e2b65843dc77a6e2c6a5a7233a56cd894b2725fd0f4f45bc999391c27e8a792f27e316b082c243cb89ba5a4c10db0e118233c768f72152f0dd13a1592da6e9a5215394344fc768f70f72f642845cc11fe13e5dca588baa642a361945acb49532b23852f0a5b4a26e4e82ccb39ba42a729e86988509e93f2966089933a8d8724dd5855d1e516b2624bc9c87b8d358591065d4b36d69066ce29b32d6b496d272329c212f1d6b49612665742fc698f72969b9927e85a49fa361acb087d96b1a65ec7086949b8a9a9670a721393852f4f41776940e55d46c979da1232a612f02ab4865214359b61b66380547ba461625ac619390a790f774adaa66d9a6142769fa4ab0a2fa3743045b93906ea723345bafad286086d31a1b6624bd8f71de385690b48cd584650cf1592c2304eb14336c709923124221556137433a6251b2721d6ad89b90f30c36c6e989272c181b6b09f652c3746dad2335430758dd1c250d7758da54f40db4f4b70eb57c19f584568854bc2b49ca7a708f10695612dc1c22c6d2a729e95f3744bc5093d3b5850db1c26d4316435612e24e426e3ac70ad2584b1b6abe8af9770c996b37e30ca9ad22d6b093936c52ca9852c63aa6b493938476b0a7e94a1d62cc53c9c92f2a6878d31923c43746492f097b8aaf90a186584d6b4a09f91728d4315a16d07a2144e8c738476a5e16d34a57ceb4e47144e5a52b6bea1a16d1f62dab49391332be3ecb494369450c869536d42e2b199b2d664ca9939614db04b90f29e45c779b628e5f9c934cfd0dd15330a21e57cb4a7e1ba3244ea8e8d8ad14f0db17b325470ef4dcfd574c5)
)
)
)
)
)
)
)
)
(br 87
(br 110
(k 8 20 0x7f0e143cb490a2b25b830e9790a5186b54b3042826248534a9c84bc851462949c98a182384d503428796946d4b1615041b49fa72177167704df93f4e5590a386da7ed28d089f95f2b2d2a7228210f2d2a58b727e4e5a546c16ec48d31c20ff2349c8d31c246c4fcb72d2d2ac227e16e1246198232e2d2a393127e8d88793f2be56539714950b096e52c52d1b6d40a32be648691522d21ec324a352c11a1a4854fca093946c51c649392b244cb731422e6d97b18a28246cd317f17b1a2564a58bda824d8bd9412dcf702463596751c2143688d504a59ee46c52d0f384d55740c2b093727216f2729b87f8fb4fd5d0f71411c2ae93f35426e5042c2d29971aa9f8a9575850265612a4ac94ac682b222cd495b2f64c82b55922454a7252cb59473945a49cafa0872145481c2a393f1e28d9395745748782465055d2d2a39333dc2825a4f750c7893f3556d)
(br 160
(k 8 19 0x189764449b63dc204cd13e09197ecf8b896b36cd30b49124fcef1a52d23345694a0b095f03ec4b9ee35b3e4c4c58afb226d89f10f32257c5dcb48cd12e779a64aaea3ac1c236c2044499aae90a05910a48c699393acc50d322e2c40452da4c9367b8b7043ada1344d8c513a25427e9182344baba7b9321ee5d4ae9227e815a45ca3937575232362465980d610a234590bf0da58aba919ee709aa1aa2541b53f4a510a31a5a4d530a6d9130e11120a5a1e6d8a56146289536a34cfb19e30a52c4a85889929633cd53dc21e614a516e50c28c7e98a6d4eb43446cad8c59932b66d8ae9e23842d2264db14b2f633ceb1c252845d5b2d25ac1d667d692be97b0a2be34a3dd5d5d53d)
(br 120
(k 8 17 0x48c5fcaca1e36c624f721645c98819eb5a162fc6da7e6a8e08ad93f0fa2461ecad162264c71871a6518c19895ed390db1a68d87b865c8b8b895d2ea67a1e34c7ba96306c4843ccf864593116b7843ce8b363b664c4cb22b3ab25f42ce31abfab25f55f10f2de64cde8a31826843144caceae8c98b38e52f614a638c11d6344ff19333c51ab69c86aad622e5eccf88b93957cc496b034d772ea22c1a27b89959d39565434d457cac8ee86dcc2ab21822649cabad28236b593957427d5971434c7f91a4a8acb6a32267cb383da2cb4215f21e52c7b93936c956145ad5d5d42d2af959034d7725e4fcbe8d0abe859134e427434c9cab22cc85a86728a195d4d53d0b316b42c8d8bf10b36c2b6574aca72094b58d54d56d)
(br 100
(k 9 22 0xa5ab251cb6a4a50c7e93d10f4d45b85293531c61460cb68a5a863840c75fc9f031ca392620d9328660d2f0df89190a468a59694bca326d2516d0fb1063d815c9790227446946214bf01fca189f09728e9790a1475b4709431ec4ea4a688385251822645494a0f628c2fc3b852dad2b2468248cf0594dc7b1692b29790a2a4528b493a2462463d8b71f4c505f96914756d250815d45289f84dc8528c9198a2cca19fa0c998351c918a396e6fc4f8a5a1e929434d4eb14721e24a2dc6385b8fd4dc879d6698529351352ba3f45f9d67b88d8c512519a8786d18e3f427a51d690da60c7589a9c209f4945290b3345ac858ad2fc83056d1b15a428564439834dcaf8af9934fca3a4a3f41d6ae8fd4d49302ee42d6909f52d2526a688e10fb2963ac7e9ee0a72ec8599aa187e8990d11fa2646b125334d33bc0b590a304baa7a52830442a7a5d4a5b0a574384a18fd4345744c87d14b12351cba90a2b252caf94713f50d2f4945a4b0943070a4aae96f05853d2953f42c494a194b4d4db)
(br 70
(k 9 20 0x10d27a0bf48d2512522e778c693d15d1b134afa8950ac8410da2555d34a518da8f62ba50cbe9fa929c20a1ad224870aba1460ae92a5648f0f67b8c30305372d2ae8b495d2725bd5927e50ca3830d5928ea58bf3bd250fd0ef4945b9a66684bc3269b9464d99e0a30a395b2962098926c3b8d3106678bf159272574e11de4289284e52506d574e10853bc246929432363bcd331430c7e9392862864e4929de2ba5bc9c99e3dd351671a63ec57cd297b4e448cc196b31251c3bc3353f16739a3354716f4dda11a92de34ca3912177162918bf1d63bc48c684499233ac698ef52c34d435a426e6696729604d5e4b1306162c887fb129c810421d6f19a6d46988f048d770eb5bd3725e50c9cbb2d283ac8789ba462fc30d332debb862a5e1a6a1ad2aca4a2864fca381d634cbf30659d4727eae9fa6342d2778eb2b615f25ebd8cf246382644f6ab26c4564b3a7251d255f43225ed7931252cbe8d2ab20d32b63bd4b17d57cae8448c9b4aaca722b42eeac96e21e51d6b08ba8e7e8a394b146565434d4e516110b0858d3574ad10f2fc910609232665a5470c12d25754b159296a19ee2da43487828e5f96929650c7ea467b90b384d5)
(br 190
(k 8 18 0xc115a5d42b4488e11127296d1fa1ca1b634469abe3dc26e7789b25e5b469ab24cc1ca4dc9b0db3bc69a969283e98a17f24a1d65bd3712516e64cd315f48c2f6b6a360ef394988c52da1d686ad2a381a23bc6d8c15a5252622725dccd9892e25bcad9934d54b0112615a552c6985c5a55bcf68918f70e54dd691c95d49ca4a435590f4494494564b73ac18952caca4a7b817e27a5a4db57ca3959494639de05b82a7b52507a274e11475b45a46d95b28e56459d3d5d44e4cd0518f716e24a70b4a5d50d04b9251c2335473f414b0bf30c5bd834f4a3844991565250e125e518ac8ef2dc42cad2c20bba7aaf9751a5584aca720c325cad9fa72852c918ff19e2d2728e11594e5250a51c2868fd31429)
(br 210
(k 9 21 0x5fc3946d97150ca38d557c52d5b09a9251caaf84bc4957757d754e41aa868e5584075ba26fcc32ee25e1f6775772f2a5a4a2de44cd50bca4a8791b07757732692a661de62cb0a724fc50c6ab1aac83bc7095937a92ada19131a6149f9b648c2f6929431fa574c6b8a32622e584df9971eea193f5ac4f4b590d2eaa383f486a8e4949fae227a52c51cd30bdb6e4347b94750d8915b1864bc49469abe1ca42c97a7e12f27e45d5f50c614bda962fe4fc1174f5b157d9b17b03f59b394fa9cb21aba8cd961575471d32f643443451d7f33618d72d6b2f7009d902924ac8b1224a51cae8334699027e8688fd355716cc67c2fc45cd34f4a1897a9617e45c6d8ef0ef5c54705fd7b3d2a395d296cd85f97b0a393d3846cd7b80451d7113d644ecb12ed80a8296fcae2ba95d0c4b66644a5943495bd07582fc69a8e57c9b9faba86fc5b94351caf86cdb71df644bdac264c394c9b829e8a189193d286728d512328633c7d8f71dea5a4a27a1aa4954b1f51aa3349e97eaeaee2ee0eb3044783952534c9fabe33e0a43129291b4f474d6157427a4944f4dab66bb8cb8d310f5dd9b38a24a614aeb12a587f8ef0b79d636c7ba4622e69a86c583ac850926141a2bb8c59b625e0ae33467aee56c1549409711228c5dc6690a20525054e51aa0ecb860a86aae2ae84bd715d55914315d1fa384d52012ea6295915f49436c6aa7eb682b22dccb9222467b89d4944f42244e989494db04d82a6387e88910f17e7799a3842443e8691fa6282d6565251fa054890639b149491394344434708e52443e9aa0083bd251aa1ca0d15dc62cef1b61f633c6a8db246af989494ba8758d51c286a961ca5c435472aba1b68683ac7e98ab6a8e2da4344946a8cd90b16e354e548d3f12505c4c4a4a7d9b62ac778cd0eb3f43f4d5052c6d9f648d25395430f569)
(br 30
(k 8 18 0x5bce4abe09d4946a8366afba219b28e495b35e49baeaa58a5ab69a8b7b1a6240a19ca28677a6a6355f21a2ee14b3943acbf9434d48699f57d750ba9931933bd3556d390a595f2b69a8fd3da635710ef2de09782a354e10e520116b5bcc9a4a2dc43cd54d5bd3da0913823444ea4a4fc4d5394340eb4e4128d54d58d5642ea868e55845dc39251c70abe1396f55949431aac9752b651d355b41de9290d1aa3840eb08718b11ebb9de6187f55f36c91a4a1ee6a83bd772b2ba8af8c543470a960eb48c1d691b260778db3f4e50c99ee394d55743ac7ba1a18ab6a8e123494494759fa35418e36ca39251aa919ca3bd3f04a8851d634477aea3146a87d8d54942b2928cd1c22c4e50eb0fb2363ac7b9234954b50d69)
(k 9 18 0xe12169e8fd1892f22866d4d118e27e2be48c999437d42dd5912f2bea59b634c1eeae93f26650c5dd4b3bd250c99f517e97850c9b2dc4bc5f95a2b229664452d237d450ca5912928c89c13125658d15b3f43bc6d52515a28e7eaba72834d252ba2c414b7d4ac97b2ba489ca177494d10a5a4a778e13144944f90d1253625c54b09284514ae09314f5851432962e257ca5aee42c34c5ba253427e41c9854f436cd68394341a6928d89ca6287594718a322565255b412534c75abe1caa395b19a4dcfd5d431251cb68b71fa24aa19ee21636c589ca21e1fa7b90b384d50708e5177494ef06a93a6d8f70c50b316e30ce51fa3547b8998e53bc3dc618628e13bcab4dc2169286d9fa1fa574f713728e7084dd2516e7582864fcae9ca7f8c98bba4a758d520d230e50e52ea9e8729b564c59c4dc4f48564c5b486adeac81c25d8eb50c9b93d13d2da43492adeaf8df9671ca31436d2552c3f45b8a30b5a7e2f63853d296e1aba7d8928af95915b57486a7e1aa1de564af86a8db6252515f1deba85c55b5754b072b125ec7b8eb1862b2c9a7a87830a8da7a434384394ba88151c9b9fa2dc43c9994b26e625250e516e8582c861354d30544f4c28c2aea0cd224709fa2b24fca194b17e0bb13f27adbabe56ca598936c4884fc17e2acc352ca19de48cd10ef34c3045d43089d344638d33ad250d302747b3442487d3ac348b11c23f4c515921a2dca18e109d3f4d50bf0b0a964bca3069a86568b704b89a1b430c978ac991191624972441ac6981d02a44a4a19152cac8c894b4f57514702a2ecfd39401)
)
)
)
)
)
)
)
)
(br 73
(br 146
(br 100
(k 7 19 0xbb0ef0ef10e28d750cf19351cc1a7a27e27e9794756c575690c993719f3bc87aba46cc195b25e0aeaee9bad2ac84d46299e2cd4b3ac5a42eeae9694fc9791b193236ac846d5f50ca399a14727e3bceb34425ca19471472964dceb34c2d26694342c1d6a399f2ce2be50ca385394752d2f15f1de64cad94342cdb0758ef21eae836d0f52ce1)
(k 9 21 0xe126a0694db30e3456d4fc6a89f9ca3855f1391391eeba8eb52c5dc2ee66c97b7a62cafa960ef64caf99f4e5590afa6664c26a5ed0f4f451c68cb8aeaac8392cfa6a2ee21e9eabe4bc4d55b04bdc1694baab2a588789b8f752cb69594e57d0eb1ee34c6a82fc75a6e33e2d69b8d35643dd67034db3346cf98710b5ec6dabe17e3ad5b4f49982c53319e3546d9230bf0af97ed1923116ae830a5edb31fa3ad0f26eada7e0ef25e7d8d31a524634d5f50c0db3ec6aa1e1f69787daee09b43c2ee87a5e758bba6e18b2cec4897ab25dcf752c3ac998f71aa2ee3546d9890eb3465c4c4aba56c97a7e19e21e3dcb39b61ee6a8e552c25e57cfb0f71caa5a861ead21dd3524d90d10d0a5ad29b9122742d24d87d2440da2752334428c668a90bb0472fcac9b30cd43cff1a60bf1fe48c9faba6c4fb2167289790f04dd5d51c5dc3156952cad99e1fe6886790f16e699d61f646c26e5f8c59771d6cf9ee15927a5d91b17e1761b47590a28cff0eb2da272ac86195f246a5a1e70833d770cf33eb586990f57c34d7d02255f3345745f8a3326678d14fca181a6758cf27e57d5d266a3834a9b95f28eae8b595f21e34c999435a421ebba72ac9de4684f53911248c9994314b14a075cb4b129f935296879fa51c978af93d25e859b607a1b4519fe1520972da5650f28e32625cff17e6d9f612331ca58978aca1e2ce2d2c595925ea59b67b88795f2da33e43c919ee27228cff12f1590d1abe5654b27e4f50f0d66d99a1ee10b4dca391b10f2be30c85a46709a61673dc3eca5a5e3fccf10f1ee3fc62cae93f091abaa38774ba98a6254b16d13228d5b33c1864bd4b36c14b2f267a8e43cd33ac64c1c2c990f5dc4cd5f0758cf574afa8e1a517e43d772fa5d53905f96936c2be1465fb4664ccf28e2953f15f2ee51d433bca1)
)
(br 154
(k 8 15 0x35e6dd375642a45085891a09199e36d9f5f4234508759a12eebeabe1e2284be8878618ff33d5f5d432221ea5aee322c18c5abe5b46bcaf99f322b3ab20bbb42b396d39a6955d0eb26664c5ec9994b0ce0a119d670a58a130e68c7f2664785b58733e65d933fd5b4e4a385d50f32221e4dc19e36c61a1e3dcf134aa58d8a8e1591caae91a6a83dc758649f657d5d0d326e45c7587d90f1ee21e5d4db2846481b6879f61a68b8eb57c2ba6d8ed1d6b895b52c21eaf95d4e4fd1230f13dc778d318757c0fb1a6c899b5643fc698ef1f6afa665ec5644b8db0bc9ca33e59c4298936c768e13fc3fcf752d43)
(br 182
(k 8 18 0x1471ee3ac9c8684c8a8250ced00c4a91e22851b1321a5724aca7213f2d26e9391a234c27e9c9d616950ce14342c25d43e8a1122695412b212f61c788a1048a82da8564af9614bca0b4a9f8698ff2b257c77a867684bcaf96e17521a4e54117557c1931ccdea7e7d83990d5a4db0af92e1dea391721e48c28e28cef2664e4eb34cfd3141e2ae88905c45a51b31278aba9f8e10d2aee0c98b75ad5d11a9f9691a159c695750b0a1aac9ee0f72be5a4daa7e5d52f09f975574ada621774fcaf95b4cc2f65d4235690dd2d22355d3dc6d850491aba5d5132360fb2465a4e795f574e151c11e234b39333dc9f95f1c248d4312f21e4fc1f68785f89f84398756cafa1e6d89f88793f5742c5693dd413f4d5)
(br 158
(k 9 18 0x2d20ad5746246dad222ea0a360b5b26b495f27e5652f2721e21922851b11b6245aca3a82177744c49834e4402c498d0778d31dd3ac491971d63c485182bb98b5a41d646c890bb95b575411923127d4f69b15a460ac209c8bf2d6ec88b182ae838577316b496156436c6484fd5d2ce56c34d5946c1595a48d9b6978aca72c288d9390af947644c48f4b0ab484fd6b30a60c9cab21915a56171495050ccf8db51cacad22d23055d0504b72f6304b4abab0b6a28273478857da906093936cf12d225ea0b0a1b6868645f530a584608362c2ab6304a196b1773a6ae9e23a2508615b33165dd69282d28b4961169615dd0c932234439046cb595f684a0b0a8045041d643d4146c609a52726a55d21a42aea056889122344ef06d946174568c13dc26c778a3236758569a519a70ad221a56450cd18d19d6b48a196921a50a7e1a55a464870a360e15a54352c4bc2b257d2f1c2b48ada362cea5b0a2fa6453903bcf75a4af94b0c93ac694a09696157529415b5d50f27223643d4b0a70fb21e18664c9b0ef34a5384499b2fc59a361a61fea18b32b43843ec7b0d32868596e34a36c57d0f17e97ad217b1febb87fabe52c9f96714b2b234d1b2d62ea46cb396b15f5a49f87789d5652f04598d565433c4e5)
(br 134
(k 8 18 0x1ee3fc9793f34a2dc4fc8bb2656c3545ba663622e2a5ad22d24fd3103dd3f04c9ee6aac256c3dd4b0419ba36c76a5ea0852d930b727eb4ab22822823acd297758467d594e40c306b4bd6936c4bc2dc9c9d63dc850a31d63f45689531422e43c6292f5a4ac93913928e564eb0eb3dca107b92a3f4c91da2d218a879430a393718b52cac8d15a4f7355750b3ad257c05a4669eeb59aa57c918ff1da2be75ac29f9372720eb4fc2e29998557cb49395041a657c709aa2941693ecd550c9c8b4aeaacb1a2721b6628978fd1611fa528294c2ac2e4825e57d6152d396940189fa305a52726d99a2722964e4ed5d57d)
(br 126
(k 9 23 0x625ac2f23689536c3bc9b89f216764c90eb1b6b483bc759a636c9f8758db5a5b50db2d21827d43060114b7443bc6d8d31613841dc8913f26e7da821863847597118246817e699c23165e4db2e2b492ad2843cfb2161822c4448695372f23526091a1124dd413dc15b43c7ba826d870b8a6a8248ad13127e4485913f20417e3bc75a8e43c9893927e469ca0bf142af95b28e1142a82d250a824dc5f88925432298829c8babe61cc5a962beb5868d1756c266af94b25ea189795f51c6a4b88b48fb2546b19725e69cc50978c23fa62b7a6d8628ef0db30e5dca3a621de999370ef56c18a778d4abea194b1ee69812ea3ad24cc5a4d4abe1373bc4aaba2d25755b29675814a778529b63ad410eb324ed08798728e1612babb9eea084a8c50b2225693540e625c52c810b22942fc6d90f29644ad2574e55d41b63acb8abe3942d25046da7e43c9b9c516922e3525a53f1412f6b08afaf21da35475a6e0db5053969472abac68a59372d651cb88ad9c92d27a4b8891112d289796b1c934ab086d8eb5a4c5051ca58ad58436d690878dab898aba8d2a721f645c638ef17912f1d645c87a9622eadad24e4e55f436cbb8e1192584be8e505f5b136d690c90db5a4b8a1e3ac43c649692e2584f70b89b615f2d636db324662d6906a57936cb49429f86d8e51d64fd2f169053ad2a597d4c457cb88a14cc0bf34c7b8eb52d3717b2f25f47293f4e585)
(k 9 21 0x3ac40297961236ac9330c28eb0e9a3667abe2c228cb896752d4117150c9c89c94b21e7289f9a5059cc4a7ec29ba51c04593ec282dc859672553f28e0c49ee3ed3f26251d6b374c106d95f25436cdd1411925a436c1d65b95f374954fc615592620254dd6150f52c5a4bda8e8d86d8e109b95b2c2bb97b0ad0e126e694312a08c21dc950cf9a57046193f56585375390952b251c2d2a595926251d1b09f9ba5a4c28b718b51d610b09ba9cb8a16146c2c222cc117e46cdd6d43b47593f17e1b637433c2a4509ba5a53f2b206eb0a6d5771b65a54b0648b22a450a8e8d813f28c5b94210a4c8a93753931444c77862ca5a8259cad95946c6084dcb3a829caea05993146c9c92a668699a51f617e34cad8bd8311126e8878bf0bf19e788af8b7152224dd2d29f8b495f4c45dc62cbb8a3b2659d69306a5a3616657d7515b34a15b27e2c459c9931cbd9e20db146224bd9fe45c549ba9c9ca19f2ce33c6cccb8e11132ce61c744d4b5ec29a543d6b2be0f159cc5961059d0f16633d6b3ec2163156b36c2d23044496e7ba7e078a169f96156c4fc10f505675ac89833d1333e4fcf72b69b89fa6210f1eec98af8c54fd590d30c39a609b16e6e98e0c11a2385615a4bd9ee3941a67b9b648c1ba234678b73dd1351c3ec6d8b493f3dd4b06db0a0e15dc98a9656cb39590fb1b6a38af8b718e36d3f46c1362dcf715f0678996854126221ea59e2395753555d14118a2b2d693914b3957d)
)
)
)
)
)
)
(br 59
(br 172
(br 151
(k 7 15 0x52ca19612fa80465caf9431aa3ec708f74343c4e50fb21e57c286286789933942447897d382d28951a527c33c75857d915fc8530ab48468f12fa57cb397f30a9c870836cafad23c45b9ca1864aade9e8628dd1433556d17d2f26f4366bb9d92fa70c52c878a19eee08a195f1b55dd910ef286b8ad27241de3ddd12d243d7505b4709d6618ff21e1d6c98f75bd25)
(br 106
(k 7 14 0x3dc5dc18e61ade67ca582dce51e20fb5dcc19c267d0f06199f5bd2315d19e8980bf574ba96f5acd33067ba6e1ee306e685d8fb1b62967b9e229667c1c2de88d494c696b6453515d1ba434b08de94b0912352516d5d5470f723652d4307daba434434d29433dd3f)
(br 214
(k 7 13 0x4cc928bb98521a1935dd252da5f45f55f4e439292a9619716d3cac897d0c9296326be9d17252517d3156f143024aa59d667cc52da648e515f26e43cb69e25f5750304e18955fd252ea1d63bc709921752fe65caf9ca314609e22fe6eaba0c8a7a74cc297d2ea384e50e550d69)
(k 9 25 0x13918a4341a63acc1a72324b5a6a0c52d69a9ca16e2d216f48ceb16667848ca39691b734ac89d63ecc904799e2eccd1a13a209b48c598bb33c48cd319a728d29393852506091b67c326878494d367cef13923633e7799e18246d131fe0b5b3e699f613524acf9ee0954f49a9e22fe5bc678d328e7581b56f31a50c5f446a725a4e110d3741fe60c33ca39d6385250919831bab795f4e452cafa36ae84f452b4a334678af8cf61462a7e4f85a46143bc7b93d296b49c90e513abeb8216f32636c9994b5a5914941ca4f56913552c9fa862de714c6a054e417536d2528631a46852d2531a4e5911ca2be2fe09136c678ae97528d3909c9b633cc14d4c28b798526a9e9e2e89622be17d68cc19231fe0f675ade1d636c7fa6630652d5d03d9de48c758239feb487444949ab2265cc6ade5b4c297d4e42de9a98509b947296758af9693bd255fc3c5750c69852fa9c94b2665d56109b8ff5bc5bcbaa66b58699173a21e224ab49754cc2ea8ba96a189e94b22e8d98609fb4a9b9231f65a46e832652c8b90f34c919131fe1a6768c89a51e2758d29c29a8dd1351da3747094a0bf9de9a96d3143266944ccdeb229a93d2fa72a0509ab825f58509a8e50bfaba4d5d13c4beaea9c8c29755841de1d63fd4b0699ca8ba6a3225a4d2ada072a7e34da536e1a55a59331a4e49aa7a1d634d0d50c2846d49f850b0a51cb3aba5f45d56d0be8778d33c4e51a5214ad8b494a2fac2a7a8d86399314b28c8d90f05c4c52862096d3ac26eae94b3ec4f4608209d60c13bcbb21e0fe3ac4dda3236618b333c17ee89c10b33262c569048d692df009392eabe84cd692054e43bc489bd1621de2dd690ef4e4bf644e5069dd9075a6e43dbd5bc6853920134234243cc9574e149577)
)
)
)
(br 176
(k 9 21 0x2be7449f9692725dc6a430ccd0859ad282af9711a951cdb0db3dc5dcb79d635a246a195b11352c64c7793725e59c6c4c29c98649ca82768a08a0922304d51912ee51c769caba8dd07d87d9221faa59ca0fb684448e13541de2466d8e13424a8768ef19e36c4c8e13ca694c513727ec284e4953341cd34ce11233dc9f8cf1326aa8218a18918ab38f74fc354da9a51caa594114b0993542dcc55c4dd03ad3f19351cb70c53f4c90b399f3946d94b282b4aba1c92965a4d98d6aea6941893bc9bb3e56d853f46e815f30e7793752c2ee5f8ef2bea39fa72afa2be4bcc397b1695bc624768eb4fc5e53903dc915a4a0828cf74fcd51b37146c49984ccc9923374768eb4fc3fcaf96930650497a962829cb0a1b111716e3dc7f95f4ccc283acfd19f35297a964e5a519abe8ad8eb2ee2be6f4bbad21321ac69afa325754342eeb48bb88d189362b48bea964e49f8afaf60b7504a58c11925a55d69421405baee4299f5055d14aba8a585f5a51f53d2794e10cfaf60527092202a2259101fcd31f62fc915dd693953d1412be6446450d04bc9136cba8c91c234ce285f4db17d3bc9f8c91527e8a095f3c261cbe9a537a7698a28e4fc979ba0aeb0e5bd470b796951cf716f4bc122b4a8609b36650cf72ee42d3f3556d)
(br 165
(br 174
(k 8 19 0x2f643caf9e269436c898f75fc27c5f86cd1718657c5dd47085334334c93bc918778c53946a90f051cef34e6190f13e324fb0afb3e6cc51da736c34e1debf99351c48d3f26e75837e505231666cceb3dcfd0ed30651c0f133d7715b19757cd3306d988b8fb19e6185f8db19e30cff0e51ba34d1346c1867d9231a612333c699d6306342bd8cf3bc1773acc316648c33ea392334c6686959f36ca10d799f37e5fd4721e33c3ac679de34c6d99232e62448d775a42ced99693dd25)
(k 9 20 0x5dc43cbb8728d31b643d5f49424626a495770f3bc26c5b36ec979a70ff14a69d3d34a3065dd7f4e49882ee45c879b33f48db4aa0afa04fcbb9de9288b9ca3c47690d1feaf98513928633e57cd99009f93dad1b7e35436c9cb1207291a6c55f744394d293336e1a61fe7e4d29ca3555f1b1272c2aee9a8af9431b63246aa62bc80e557cfd644648f12fa17d3521e8f10ef057cd33bc7d8eb21e7eaee24a1e23955f2f6e885dd1736e3fcd1a8613221e56cf11ee694d54d413564443ccbb42bb8be99125e322e884cd911423c46790f5dd5f4e426a789910d897b57dd10ef2263ec4d50f1d6bba7a2ee34c768d527aa0aea09d376bb8c293503adb14d4495e134abb9bd5e450d310dd8f125eaf8eb9a15dcde8ad93934e2ee325a1306c29a335aba85dd5f2723a26c57523650d3d5bc51c2ee76aea3dc2eebaa6221e3bc7b8ad9aa50d355c430c768d511a07f9bf36c768c397b3966cccf872aeebea6a434395250d997733ebe84e9e2c28dd4e437a284bbb220d890f5dd353c461c2296f17f5dcd6afa3257510f1ee354549435c43b4c29913125c4a18d510f19e45c7baeaa08788c9362236be9414f56712f17122e16721e274db1caaf9fa19f2623dcbb8eb08692328e3bcdb3ca5dc7598a7e8dd0cf9b68d8698ef3957d06d97b1d61932ce6f4d19b615f0fcd310f17e4bc7b9aa3acfd6cc34c628eb1aa435770813957506cd7d1ee979a108692365cb3abe19e36dbd0335b314a2fc9b93330c8d90f246123324619d61862cccf1aabba4a11728e698db0cd1a65d4334699ca36d430c30c919e19e72aee3dd254f569)
)
(br 161
(k 8 18 0x7d83dd235bc8d8c38d697164c3248b99a2e2395a50db17714ad2867cd336636ce5177366baa7a0d6b3e6d8eb1c2868355b70e29aab79a55b5690618731527d85d5312d20f692561d691b74c4d3b3e0f14cc9cb660e51cc0f133472ade4e4494ba85b4ba9696ed6f6dcbb027ccd2ed9f12e26a5bc33575396698ba92546d773bc3bc708e51e21a10ef5dd3961c4c4b6886ad25dd33076aea8da2e3523945692516e324768e119a1b63c466a6646cff12518e7b4b59c31e225c29ccbade9782dc7690b3bc25e2c56919a728d54fd5f)
(br 163
(k 9 17 0x67cd78dd26e504c98be8918d518a4d4baada6a49eade2fa3751b0f724a4f47fa7e2e24d4928baa7a322694c1ada1ca3666bc9888d3046ea6646c4f53f57c4f41d63fd6d4fcbc8afaeaad8d283f4c567c668dd1a53263266b458b3e794e52622663dc7583546db2614a3dc8b99a1b32eed8b4a7e834c91b26112d29caba81de36c7bb2670c1ca598c36cd2f19133e1d6505931c23f2b78db46d3d07e98a2363dcd51bab6ad206d830cdb37466b4a4a8afa6a0ef3347b8b89b60eb1de698b107599322ecf9b61f6b398a34250464aea0ef1ee23464a6e57d350cf8525dc778698eb33e4683d394fd02dce134c9f87e98e33c2827d9b61622644d8db9c21b52c5693dc3dd130699133dc7091a1f66e9aa0d334a314e11752d2314eb0678ecaeaa09da19337a59d692be694e515f16e354dd46c1872fc9ebc2123784b117b69418a734c19d6355710cf1891f636667cd33ac1d656d892be708c495f36ce483ac70a6e57dc117b06d986af84fceb1de57db339a1a33269b9235dda12840a31669b98330e0f69189f0bfa464dd71171246df9d63343bc469a61373ac919c236cc94955d)
(br 173
(k 8 21 0x2fa4dc8b86a4e51d64c444ccb8af98343d754bc1d65d56f4941de2357d05999e788be96b34d1b0bb9920eb1ca92a6e21e78aba31234c30c43c8d8eb6cd2f16b3043fc758879b6928624e54c56902958943c49418336c69a1eae8fa9a55b4978ff27a4d4e10cfa6a5d4879373bc5dc4bcbaa6e7583bcd09893946293530619a57cc188795f30e4dda15d41ca7455d5e43129a9755b4f103c46fcd357c91a6a4f4c198906795f2469a8fd5b5910394679fe34c75a4a2f23fc75a6a4346853d0ff24a334d2ada4686849509bb4ae88e52da6ea723540a342c649de3746a8cf08795f18220c8d93331c678729252d646cb33fc4bc679d69f8bd867c6d9fa4f48daba43411b6cd690d31c22548b93f5746e90d272c281c2c2ad24346a4fd27e4e4a511b15a5acb689c8eb22e8685f8779872be45cdb3f4c505a4f29fa6d8cf35541)
(k 9 17 0x5a4db254ba93517b1d61d66159f0bf14243d770bba6e3265ad87684064a6e43cd2b26bb87e5a50db3256b6a43125dc75af63dd694940ab64cd1aee60c2eeb48a15acb3a361771c234d250408b73ac7b8db2842163bc7f9ca789834e42de1834949793930c7fb5225e6bcc18694e4af65a5a336ebb8779176cc0cf4bc3941827d8f131cef30c8b8ff67c272618978c318324a7daee1833bd9f22ec3831c7799a2726da1e1693bc769350728e1386cf8be9752f6d9a4a2b45b97705f577366dd8b74e4d30d99b65ad1357c1f65f9a934a31a5fd230c91da3fc91b4634a0f43bc649a51bad4b261923b46e9d121610b394778a1192d0842c7e9ca374778c5342b4ad6193246bb8f72de1aa3756b5c410b32e6fd6727a5ac374f76cc2d2d1946c482e26e8e524a3543acc943c46c608d53c416e5dc729d63746a90b48d830dd1aa2f25b4ef23618e42cff0788dd3ec5b8bf17742c494ff48c3953357d3f02f9235d46e818abbb3e3dc43db50e79d95ecc999f5d4fd0bba462dcd50ba97f2d24c4950db31410f6ccb699f2fe7b9aa1461da33d0f46d6b11b2d63f43745acd99833dcd54fc0bf8d55dc67d6927eae89f8c52d23b56d69410e42c999771f60db4c49b8c534c30cd53f4788cf17111333c529daba85d44a8b13c470833d752267688999f374978978d315286b0a2d29eabe0d3386b493f2664e436c7d8f71c21b62dc36c234f71223856b070ad6c484a8b77d45dcfd07d8fd1eed0aea6a817ce4a1e44c7b8fd4e55d59d41)
)
)
)
)
)
)
(br 45
(br 146
(br 173
(k 6 13 0x69a725bc4e4e51fa4bd0b2360d999f5a44692343ccf13927a2cca38c702344b92f2ed370b343c5584cd693065f8c7394689fe33626e5dca384b93e599a326634c1c265d0f60ceb)
(k 9 20 0x3947086cc9b9de698c191b1de3262cc69877abeb488d99f1dee48728eb1de0ef21ec99330ef34c244d50ef3dc48ceb5a4e484b8eb19e34c77ade034cef5bccf19a3944bcb8872b42b4aea9b83bc75ade5dcde98511b33ec889b8ef64cba818a67d3724657d772ead297d4e5590f70b71fee18ab07599e5dcaf94210f1ee6a95f1fe3acbb8ef5a45dc386c98d32be7790f0cf1a67582cce10cf1b6759421de384759921b667c5eccf95934c3fdc30eb1ee45ad29e83adc30e12846a47583dce12853d1929a8758d11c257c698af94207ba463fcaf9975bcbb97534aaca72ae87b85f9de3ec3ac7d8b597f6cc33d772cc36c688d526e395930b39ca3acb88db48c2fc1d6879b63447f8f71aa3958305898a354314cf17e0b71aa918ff1b333e999b60fb1fe6ccdb3bd5f4fc0e99927587fa363dd690b72ce999391a616934a7b99348c09f0e6b797636c688e10e50a936cb78e13ec918d357d43030631cfb3246689199e1c266c478bf34c33e234f73544ccef5bc4bcd69a15d42dc678708f71469b8ab0598eb3dc678ef34c3263dd37034d934dceb05b99b3ac449c236ca10d33c23c27b81f6ba8953265fce09593ac5d4db2845c5a548c1423155927e31c1667592318e33c699f636c77992ae84a88d1750f748cdb2fa46c7f87d91b2fa72ace15d2ea4cc919b619e7f8638cf27e778e157d471913a22841ca3ac7b8ef6f5770e89911331ca5faeed28bcafa7243bc68cdb12f0eb5dca3992684be8e55d433cbd8a3b260e11aa7b8cf48ce188b03ad47246708cf066dc364cef0de9792b2bf98721e3dcba9b650833cc990f3ac7787599f36cc957425e758cf1ee3bd6f0ef21e3eccb82ea315770ef28d93166678f71aa2ac3ac67a460acb167b8cbb126cccf8316bf9ee978c5a7e6dad21b651c559232362fc1b6a18e13bc67abe0cda1e51cdb064ce543ccf073d8b36cf759d4b)
)
(br 154
(k 9 21 0xae90f0cf3bc3c4639da15f56457d7d2f65d53d15d2665f47b8ae8f74dd470d899e5d43fce517d2f26d8ed1751cf36cf703850f08d1d618b64c8999e314728e152d770ef1a15d57f0ef048d8b33668cf17447b5c10e098e68cf2b22b78e19a133612e2b4cfb22b3ab2382b682c4db17e2f2758ef19e19e36cc58ef5fc3fc778db19ebe8789a52da19e3ac6996d2dec88ddace2de4ccb718d5fd5957c5dcd088d1f93da0f72ee2f9cb18e182b38cd946e89e26955d0c38e119e65c48cc73fc2ee60da90d33bc75abe166b3ab69c82ea6988d03acd35755f1f65f499a8e0fb21e3dce10eb3948b8ed1823bc316508c91d60ef21e3dd8b5fc59d9336d4b3f40cf1a648c6bcf73c55d0c71ee43d7500b35dcaf9e28791733c3c48b9b62265642ba919333c4f70cf322c48fd34a1f624657ccf2354b2b62963847d8574a59ee46a8e6a836cd29752ee384f71de3ac6985dcb3b2266d33069b0e0c145d331fe1de354dfadeaf83ad5f0c51c23ec519fe36ccb8304998a33bc6d8b345c5fcf70cf8f736c7d8ff59d4b15f51d43)
(br 182
(k 8 18 0x87b42a08f13221d63b49ca1a054a8e5051b1c92b29c82b68795f05489128d3f2b215d374ba9bd51d1b1612fa3c4a09754e43fc77a862fa57ca08f1272e09da27e36c8b9892823fc2663d2b79673fc2b26e8ed4fc8ba862fa50433c6d9d69ca1a11721e0472467d8a34fc5848b966162b49b62ea2fc51c9f9b6324ed0aeafe48c9f9691a607b2825f9920db1cc9c9de759fa62851d5d09950451c999231a634251c4d8b75045a5433dc214a0b221695645055d2342645b8cf21e0fb30e2fd5d0d35a421ed29692469f9ee10f3f29f8894bc988a396b4ccad85b95928e2cc638d31b648c8ba8615d3ca7b8b3504dd0fb1ee05b9a63dd5d51c97933286708b59a50fb21648c6d8469ee9f9312ea788a394302a2be50ca39b609b13a245a12661690f75744fd616cc2f84fcd29932658b36d4115f28e3224bc638f7504e13f4d5)
(br 158
(k 9 20 0x56aba8d857cef1d6b48ac9e21de56cb5a821b32beb49594bc9c8698c92b23c4159765915a4458788db0c49593a2e9878af63851b15b26e304a58c92d2b08c49612b29caba0bd9020f11b6b59822249cb522ee5ac504b59471b662d1b15d2be5b86d95b2be9785ecc6b6662cbb982b489785dd1b1d643cb798b5a4ae939565e9032ee59475a4db0a316e708ed4343bc3c4db1ee1a53125a55d2821a6ad878ab28d8b49594bc575396143d2b48e13425641d660991042989644b0ad2435a509d15f25e644644cd9615a4c1959694c907b9b61a92364e55d16926eacb4a78b8a4a8564c494136251d690bbab25a55d1691b6b0b6a3b2684694f10810726488d86db625a4d09412964e5850b59e21393c5a119258446cd0a820e55d0cd8b136c36ceb43434a59c5dcf17746482eead95f685852828044c43927651b5041c9a934aae8bba1a42aea2de2dc9790f2962a411b26c3245f95250c9c90a15f26c549433042cca18cf2dceb0c116e1592eaa19b644cf715f2b252c5f53915f2b652c43561272d29b5384304c286956f296be9611a55049c8a0aea7694a10f5d45d4b099f2cea5867cb3a9657d390c8885af6488489c22b62fc052678db214398c98b325c5dcc48e10d2d28bba968d851cb71463ae2b6878fb64d2f1a532636c45d4b19a34d435a43fc9f97d0ad93f3bd592961a6af9670db1a68d8bb9675ac3bc44d5f27e19e57d594bc1dea588d8ef565433c4e5)
(br 134
(k 8 15 0x24634aa595f26656c6c457d4b5a44fd310f73121ee296709aa1612be7d8db1ee97a82141584628cf1a63ac3ad5b4e418aa58a119225e5ac9fad24e55905896936c1435a4eb2143ac7e98a18b26251c3d8b11d12b2979b633ca112f2be34c629923b421e3f5690695472b252d693dcd55d43ec708eb2ea4fc2ceb48b7b4a7145a5751891da3ac33cf730a16b3dc919aa9fac24c49b93916b16925eaf8992f64fc9c88b95f3542eced993272c29b55043746a8af9854fc1b53b67d9aa7143ac7baeaa19395658d1b52721472d26d98a19f26662e0118a3165a4cf92f296b08bbab60a596136c709fa29697a820cd92f52d614e5a509896116e384af9592824e4db334584685395d57d)
(br 126
(k 9 20 0x48c9c9b61d66486d9690b09f92be224b49c218b3dc9c9a60bfb0648cc9b163ac73569060d415fdb336c951831ee3665c4db2d23148569427ebf93728e5dcc58698b59d328e316919b662b6a4c451ca58699b3246234684d4a827b85f94718b2620ced296b504db35459ca58b394b51cbb93111a4e4e51692ba2d228cd318a043db33162444d48cde9690504b0a463049896962c282af8b595f57416965dd715f4bcb3a96d992a6d857457ca3ad2504db0bf13248cc93ac2be25e57c87ae25ac62cb892f51cdb2947d40db366ae95f43c778eb504c88c93b432e57c979172fe2fe2dc5fb1621c29657459cbf12f29cbfaee7ba8231634a7b8895a4d50ad94b1760db0c748d4326e52c6991215a3bc9b94b205692ba72aea2be31636c9b9c51c20b48f7246504db4fc2827ba6e0db1c2a0a72d28e55758d0b58d8ad24e4b0862ae26cda50568a55a45a5671695c46b5611a56cdb50eb0eb1da36cc55d44dc18a36d4b5a4ad8758ef25ed988b95f6a41deaf9674e4e515f1da98afa18b2963bc5f9753526d8d304291b36c768ef03ac9f60c2157752cba8a53244fcbbae25f42cc918b8875a4645cafa96b48ad95f4bc5a436657d6952cbea622c299825e4fc91b66b48a11a69b8be9614e585)
(k 9 21 0x21e48c448cd14125e0e47890a2826d8a50a590f56443c77a8251825e78a6e51c28e59d4b246b082cea5ac25ac2ee978b757d4133c9c89b85dcff1b61ec97a727281d72d24dda53749502c24aa7e56c989470a952cdd30434c614db1de33c6e8518cf0a93742dc518dd2553f2b24c419e59c7f8ef6141526d8fb19e6ea9617b62ce695f51d1b06dbb222460c3065ba7e5640db21e3fca32fe4a9e52b2c29ba9c84fc951da4c42964a9312b28d85c4e69baa38a5816e42d3f16951cdd255610b097b37539714124b08b49612b252cdd6d40eb264dd0d330636c77851a7e282245470ef52c61c6797722e37a5dc18a8e11a624d48c9aee9f8bda826ea360a599e282698c71e28d95a0c496130a9f9413ca34a4fd59159714dd4e4c50614765472bea0a36146a593718210f1de28d414e57503b25193146c9c92a668778624db17e9f8e12f61775a461cb48893741f63fcf11b621e6e88b8ff3665dd6952c36cc3a6216628cbb85f8e63065a45d0dd22418e61cc51de57ccbba69fa3613f3125dcad9322a40ef4fcc717734c8d97b3c456cd291a9c9ca16b2ee638316b59f6b799f0fb1e23850f069a1e634bf9ee10b3c4468859ba46c5ac8589195f22c5f9f618a2165f8b736c16e519233dd3f352216ad8af8b711a9882fc639f60fb67cdb19e1a648c6d9ee1ee3266984296e3143ec189c26e8564679f645c7085b9ee46a8e17e4fc638891230c28cd5acd099e34c6d9e222e6e8878bb0bf21e57cd315f31ce117b33e61c44859c991e22c4d3089234708b73dd41048caca1e3eccf17b2d27b8db52c57c0aa698b73dc3267d8f721e342a09312b610f33c6d8f752cf11caba9aaae82b25051b6b4584c88f13957d)
)
)
)
)
)
)
(br 161
(k 9 18 0x3ec758bd8708e55dc69834ce51d6cf87bb669e83dcd299a36a6dcd9b267e84588519a5bd6d03556d24a4f4c70728fd27a7586fdb733660cd3b6662c27a334ba8eb205773bc09b5bcfb0b73966ccbf9d613527a759693bd47053b7660c5a4cf9311ba5d5330c70c72dc6da7e1da3751b0992ea2dc9e9d67f8b69351772465a5750999b631669a8e0c75dc6e98a8b89f8f11876dc29d9f1165d4b78eb4bd5f09fa162465a51704fa7e7d8ba9fe1db3ec5bc9199319f4ccdb15f2dd4759c59cbf9db3061ee51c7593f6942ac25e4fad22eed2b260b31d69a82ac854f43aced3c424a3147096d2ea4356913d4fcc902ad8d272869ba0f71d67f95f06ea1a9fa4611757c57cef34d5907f8eb4d436e5dcef1773fc5dd175d4c4829cff2be65c8b8f70868d51cabb95f5d43dd255a42ea6fc4346aad2bb9a75c467cbc97f22e2d2ba8778f733e92ab216f3fc9f8bb17f1b67bacea58478f70c996f3ec8b9aa71467c7e87d92315f2de7e9b63ac45ce51171fe76aea08699336c75b4a0ed1d6869415d477ce54f44342167e8fb0ad3dc6e9aa0db5a44698ab6834a2cd0d35467ca50db1fe3ec75aea14a504ed1ca2f8794f49a935a3953d1a614b1f6c98673527e83b4c55b4ef03f4db5d4da8e127a3b4728dd59d61)
(br 137
(k 8 15 0x1462349b8e7aba33c21a4a87b8eb1da5fd7506d90f3b4788eb29421e76a6a60872819e879d64cc7b8ba8c8a6ab7867aceac8ae93334a5d541062cc29752feaca6a5843953d52c33c86ab69c86e90b0a0aba5642ba698e1584f714b3c43dc5fd415b414129678ababa8678f11b631ce50638c89a53dd7f1b6385353542ba5bceb2662be56c4b8b72ee59d0f0aea8e5dcb398e2b65aca58a5a8e67a361ca4f49b89e97b26eaf8b79752daac85d56f51d2f)
(br 145
(k 9 21 0x31434a708eb4943ace50639fe34c6d8cf56c60cac84b8df8bb30c6aa1e5dc7582babb97d0bb354569c25d46e8102bb9853846d8d53f42b2b79a67b8cb97b33c5d4ae8e13fd4b07b8db19321e30c871667899134a1773dc7598706a89f3dc75ab25c4b7843ace57c3823544697b62ced97745c62c758c31aa678688e119e7fa965ac0cf1da385393fd5b4d41867e97710e3fd3103ad9316b3dc3ec62c639ee2fe10e2dcbbb2675adeaca6e1ca354758ad0cd91631660c5d88b1e2858e51692fe584de9aa336355590fb18ebb818e6e92a15f36c788eb3147687e9cad4aba2c25a47e8ed4343523ecdb2b259cbb87e90d3556d1670f71b635445aba1b6afa4a9f82eeae9711755a4b3a6e2ce7b87ea1e04d8eb0eb3b5a509137a6aaba216c290d4fcb587b83dcdb1c23b4698eb3f49ca960e79696ccdb21633c9bab6a083dc6d9fa3b43f4b497b2de528ae96f16f30659cfd31416f0bf66ca09fa2dcdb19a34c304bb9daba8698db2ea4c4be9ca09f9db13f6ccfb26c1ee9b89b1ba33c6db1626ebb9aa046aba354c897d2ea7b8e518b36c0c91ec73469040b5a35af291aae9d62ee36d7101ecbf8e11a62dced9d6b7817c4f9d6c98758e55d41463dce152d5949547)
(br 153
(k 8 18 0x619de3ec698d51771fe708f71d69296105dd0d694729710694c599f5857d142ba86d8eb2fab48beab20acb4a5d4b498a1ee3f4d55b40fb284468b7afa31669ab25acafa4aa38afa6a1b63fcba9251ca374be93730608d1ca7f8f71babb86ed6f306306d28b6b1a5d55f13759d39075a4a08d1423c45b4dd3fc698af9d61fe3ad3706da1e4dcef4e48bab621a1771d65d41c2bb9852be5d5592b659d351ba1da34c57cdb435391352c245cba9aa2be56c3dd770bcace57d8537a5c4ba98b03bca55f446ac21912fa51d754c4fd059d0f36c539371a63ac5bcb495f3bc564b48db3dd2552c1da8686a8fd1dab68614bd9770db5b55f28e929594fc0879b62ecd53ec69834cd53dc3eceb2d64e45843cad2843c8b8b31366d8f73556d06db4a5acad9672e22b662afa16729657cdb1de3ad753f41ee584d52726e857c52d0f28e6d8b69753bc4fceb3b541)
(br 217
(k 9 20 0x1a72ee2f68b816943d773123dc69aba9b867cd30c11a67bad619b17718e878ef1a62da6e82ee9eaba4bcc1a6ead97d4e460c61860c3949c8ed5750f1ee9eace1692722d25d472aba9eac22f646c698879971bb2d62dcd34f421ebd8c7236c1abe16b09b8f73067e93d6955d1376142dcd52364bc575391775d4216bd86d90b43c7bace1b746c6fc759a65ec2d64bd9f60d5f09b983574b690d27a4e421a9cb0a1b66aab6a084582eed299f39a5fd372ce57d251aa0ad8b336c77a1e2b657ceb1ee34d390c18b31a69ca360778fb2ee57d371ee928ad1aa26e10a758c71ee9791b5a4284beaeaac82d266db73ac3acf70eb19ec987591b0f73ed7b0bd875ae2584b58778eb504cd8fb0dd57d5d0d0a7a3ec3255f5d41c23acb69fa35412e5099346d6934cc18cf85ec7da4a3f4979d61d63fc7d92e41a8e15b19e6950f2824dc634b597b17714edf8b3b2e7d87288583995629c43cbb3bc35ecb95f19359cdb16d21a394ae98e3dd830768e51e23acb4a7a1b67b836d4160c36c4dc7d99e16e7bac21ee43c1aa8796eac87f9a719e2ec75ab60f75a43fc5b92f3ad472cd3f)
(br 105
(k 6 11 0x31c4950f1ee125322dfb162dd594dc3f49ba8208f19e7b89b1d60c636c192c5b7e77a8e19f72c4dd6b45c19e09f1b631cef19ea39d645d9b)
(br 97
(k 7 14 0x57c4f4b58ff15f25e9c8af96b43d8707693522e3fd5d26e1fe9caf609b8cd1ba9c92f3fc3c4cb8971a237425cff26e4bd0f1611468b869d0f1613fcaf9b617d24a9797f21e77a9614b2b2728d11ba15f2ce4b8a59672be5f8a718e6d84e8c13fd1b)
(br 89
(k 7 13 0x14b3b65ad1728e6d86b4978b762c30a4952f13d5bc51caca6e7084e5353c4384b69ba7b83dd3f37a1693dc8793727eac89fa8219eb0867a967d83dd3727e2f6b08c391726ead9470d7a1e5ecb48694dd51d6f1da7f81fa7b95b4bc2b21ba4dd4712f10eadb362fe319fe2dc56ca394b2824bcdb3ac14b5bccb96b27e51d8b0ae93f25e326ad93743cbd9fe2b252ca39f610f1fe21c5b9b65dc5b4dd3dd83)
(br 81
(k 9 21 0x2ce1ba67cbda8e1bd19a3546e8bb9ee3bd4107698e45a7eae859d4133e4dc575475845749c89c94746c3bcb6a7eac8728d51de2ec65c639b6ad8374ff0ff36c45c6d8ff3bd4b1b112f19e3bc7f8eb3369b867c7fa7e7d859d391aa4bcf10ff19f45c72ccf52c4bc294f722e33c75a8222e1f6384ff067c8712e878324d11ba29cf722e25e4e44e8b13fcdb0ff2b251cb7072a1e1374e4929fe11e2b4f733c14726d7f3be4dc2b252ca39fe539d621e574ad94716d35256c8d1e27790a16230645cd51832d6a0861c558db08d1e2c19414e421e3ecdb1ee156234ef1d67e88b9771f633cd52160b0cf26e67c2b633d371e2779170779562dcfb0cf25e2dceb1ac3dc3ec6e98e1f65b9170d118a374cf0469c23c4679de1ba7593e14b2d62822b6979b6878979fe1cb5fc539d61ad43c4f92f3bced64c504878c3ace21e3fc7b8ef4fc4fc9aab2272b086dab62f61baaea8e1fe6fc6d85fdd737e72cef52c56c9f9470eb5044fcfb0cfa2e33d4b08b98b08f21c5b89b14e1e229c6e9fe6d826d0f33c2ba8798728e504539ee1473fc51d2f1ee43cad9d616b43c56cf13bc2d6ae9590bbb7e9f94b16e7d90a14b14b51c9fb7e1de67d7714b0ef43d830fb5ae0b0dd1832967d8cf0fb1e233cef1d64f8cd8ef16b1de2dcfb1d635811e20d0f1366d8ff10f142778eb3b59380c49409293e2156b2feb49755645653919b16b25e66d594fc5ac8ba820c766d670fb16e3ac6d9170bba6e778ff176b08438eb22ead8ba96b27e18759c0ef65c56a829faba19f37e3bd412b2b089f8ef3ae36d5b60df3)
(k 8 16 0x8787f8ada5e59ca38ad96f21e8b89b06729c51cb736c08126e558b71cc36ca5a1e77821e52c649b64b8671166787f8cf0f636c8d8ef0b3b962ad0f0729b63ecfd2ec13966cff09b8ef5dc4dca389736ecd99e2ec19e3bcfba8e1ba504a736ceb06ea1e1ba5b82185f11b13f3947d8bb67c64c9b36c394668dd05d9322448d9b60e51da57d0f2dc52c8d8db1b4ff1771772ec338ff3bc26e8589f9373bcac86e94b15b16f15f34a6c5754f4b089a97b52da910f18e4d56d04696124acdab27f8314e51a227e6e8789412961349b9de15659cb09ee04d3bd1b097abe4f4b095b42d770b712e5bc45d4b27e27e43c9b9de12f52c9f9eec58e6c18b59772363bc26e488b5a1e7f84b8bb99e2ec4f9d60e61a72fc4897b1772dc6e8ef3fc3bc3946e9fe7d85d8ff0be7b842d0f36c5ec9b0ef1fe1de5bd0f0ff52d8b60c63)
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
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2.result
