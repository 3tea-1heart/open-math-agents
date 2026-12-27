import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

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
    ClosedState 279 (0x30001100000000000000000000000000000000, 0x20408002049c00e04000020408000000000000000000000) :=
(br 106
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 192
(br 66
(br 80
(br 154
(br 126
(k 8 19 0x17e37c098b2269af2568ce8bc8588684c2af26d97629ca79370574b15e51715d2de34cb70ed1627d428c3d8b152cbf48c2eca538414a7096a26226445c4695d166294df0a53bc3cce32e43bc35a45cdb2ee598ca94a06d8f338a2b5ad5e418b45c7b9672bea5b3a9183dab799d6b5850e10f72de91993644c900aa34c51784d29c23bd390bf1e638c8585748b8df34ca38a91e621e719da0b389737d4b2c6574bb8b33242ba58c6f9472d6614c936d3d)
(br 111
(k 9 20 0x628c8857c678f31c2d68bc95f32eaca965686093127450c6754b0f32be33ab7ab2768b7a1a0d09851323c54b59cac96b4f41b4afada2a63c4615375d433c988a996b24a3ec9bbeaae8af94f38a29657ca194f5bc3666254b4f410d7143852552d5919b5b426e6098958c07999e4c4c552c31459a6e33a33a4c57f57c928f09893b55d5ec54c43492ac6061cf359ca38ff52c78a6215258c568ab1164341171166247b2a6234c51762c45592515aa58a5b4a1753b4acb2226e2c4f133c08d15a51d4b3b4b328c16b116648e12b486843458aea08d13e768ad21aac827c58aea49567312a5892983226af96d1633062264947b49299321ab1ab29e8b3979185226b78315ed32a61563059c976ccb193730e38a6a486991346cf867ced27a294305049d54343b4ad684304529deba8614bcbda191434778c95d5cb06282f9da4bb7a0bc9950db61db31373726459f5d45d56364c614b68a537ab589e8d0adac4aa605b57f3121c4ed24a2c6868ad296564c114a4c54f0624b59533b4af99e4941b654d4b2be628a790b2d64f5315750f)
(k 8 20 0x5b471a1e3c5b91da3bc36d9b0ed61c9baa6574af89b8b51e24cd4710d37aa793d0868c4a9e6997b05a9e29e815cd351ca987b822c7b8a333c21c5c99d1e2698c91b6b38e08a334a342ce9935e43dc8b85aade5ec4dd53564624c399b0cf54c1da1ec4f98933c7196abaa962f62f61b4698baa623bcc91c20ef14f33cbd87a59d382cfa9676852ccf18262aba1b629454c372ba97933aa5982999e614642c28cf321e3fc5a8f701746096a6745299e788b909d2ba2a4868b914b21e304c536c21e10f34cb18a32b45b4b5163434cf0a58d34345a9790b15b4aea4615a529c292891816aa59e6698ef03bcc116e4c4d30539822cc778e352c918a59fe768608ff1de78848ce31de28c3bc598f32462dced3242be778f11e63ecc503dc77a9621a27ca9abe608b314648cdb07fa46294e150c43c33c399de3cc3dc9190f16d15a718868a536cc10918e25b44e8a538539)
)
)
(br 146
(k 9 19 0xca962234d31327985f85916e264eb14a0aa2a42d27d90f04fd5d10d2bab491a798a1a1626e5a4b714b08d296b496314643ccf028e4f8e6369626f8ac8f301f64dab252c8d13233a9799e75851cdf09c9e610e63d4b16d2baa399e25c77852ccf3acd315f2963f4de9a51470af90f1753f21a3ac0eb17495574435596b407ea1e3aada5644ebea5a451cacb2a6d98a1565744e93d0d32b40b91b45690d33c9185a4df272564779fe4689906f8ef1b63684521a52982067b5a1d4c5182294b505d0575ad32a2353733ca38574a38b12b2255233dc43c1562fc8b0f327c5d09b96617428c5999e27d470b4b3a654ba8cf29417415f33d596b42be678a59872bea39695744f4a52c42be4f5373fc15d5a53d286859be03dc7ea4643d6d1f557452c6295f246acb5a162ca8ce9990b4a964e50d294db15d2da0ae99ea38b49fe4699514a7799a08d162294c2b3a2b434c668b51b63fc67a7a5e4ba857ccf16a3cc2ac668d30628a338212451cb1b5a668a933c8d1b601fe33df53348d0df1fe0db4fd5f27a19eb1b5a6146d2c44cada788af8f08a552c137654fd56c0fb246fa91a174d28c5067c59236224cd16ad68bbb7a1f41c11d652bea31419e314bb91b3345a9376b46d1772b64a985048c456b4ca95a19e6e4c8867d0ea96c286154b286de8b7b3a86ab20fa99a664568a907595f246a795b2868691a21a2d443cd31d42fe9f8c3a464bc24637cb184f96a9f8d9a6634c16a2ecb1a7e9cabe1d648d436b56d1d50164ac8a2d09c1834246bb9590352467244aa9e3121231650f1d69fb5a34253c668db16e56428c951fa12333456a8efa875574e1)
(br 158
(k 9 20 0x3247e8ce8b71fa2a46e8a5b127687b485885aa60cf22ea997746c0ea115ed5ac16d2f7028ba0c136c7f8ea9c9ba67452cb58ad90b15d2dcb59a60db1d636a152ba2ce5b446d630b71be4dceb2d21d6bbb5a6480772cd531564dc5b8a9a2e37cc9055a153246990b1873224dcb72b62e9ba7e82a654b2e1673365651b2d6698718d32d65645ecb596f296d2b3a0df1d6648ad3f4ed6143acc49ed1da3347e81b6ad86da966085dcb59633f4a199a29676a1a16e42c5ac2fc4f8a99632d66f9920eb1b4db1c63b4324d08ad374fd614a50b592f16e14a265a51d660851cd33b44347699e0cf1d614a7fa7214a51c7b8ff50c2165b9fa6e8679e22163b4cd2d43ac7d8bda9658c7e8768db19a3f43f46da968680ab35a598a99762dd39392304dd33a2a61541648694a1bad69fa2962b2ce8fd3b58502647eb4a7687f8a916e14a7e9ba18b4344c9821ba788cd2d5e50374452da5649903346992a7e8c133a564b69da1823a88d0649ba15b1b654c54db93f45a8c10d39fa3042cea999b2da9c82dc7fa7269d77374ce8ba056d770cf1b6a9a727b4dd13a2b486c1a37e58c979a51772c654cb392f3f414b1fa34d5b2cebb95d674ed615d51c12ba2a608d6dc76aba56c19e5993250cdd1721972fe45d53036dc12fe625531a68786d98925e7d93710f35e4dd67054cbf92f1ad0f1f64dc3747695ab1861cb19ee4bc8ba8630e59d47059cbf992264f721645c1a761cdf3363dc718ed1b68782b66f8eb324224cd0571326ea6e17728e64826e419922c9f6ae9fa0c921e3f44a99a12f56c9f9593b59d04a99a3ed390a919a78b2a0b7304dc8d331265419e189a118225ec28950cf754372c494352c54c4a86d31252d0f2ba7682945515b694b695d3340c143ced43575)
(br 186
(k 7 14 0x2be1c96e4c5099a862da2dae2a722beac8a19536445d0878a59be3cc9b8564df34db92623a8342868f116648d430645532be759bd35a48d47057d4b3ea43c6d045d4b6b41b4fab3a7947898a69434a4bd4b6648686e438c99abe1be6999709791b57c62b4aa5b0aac9da1ab3ac6252303ad5f1df04a964355d)
(br 202
(k 6 19 0x1972d6382a9a6e4fc18abf96951c314a98759694fd893747987b83dcc91bac28cfad21d619f1ba3adb718a685370334dd5fccbb0e48c3256951cc892f15d18a374a3a623fabc9333f4a1939)
(br 174
(k 8 17 0x1d69f9be5b8799b6564b58a388d9d65fcb58369c519e147714f6bc25fcc48c10325d533c9f8ef46d4b0704e2bc2625d51c567cafb0e0d0af2784f297f312a5a1e0d6a9657cacb3b049da3ba675690ed1171b631221ea987b3b43a88d46c45c1d41cced37d7f09521e1be4c4a38ea4dd6b3743aa648b19321de98828e5898952c58d372ee09f37c6dad238a3cd3114726e758ba34215352dc50a39b61b6759ba1b6b48ea02545d5a5c51ad37498bca0ea8bbbc2bc9e552c989da7e818769cbfa960db5fdc52d629633e46c6daa65accead27d4fd0ea1922163247513f13f37c305535ac54cbb93f46c7e9ba16743c4fc2ee43d4b46cdd13f5ac798fd3b585)
(k 9 19 0x29e359c21ba5489988b1b622e6e8878878c91be1b64bc799d64c5ad1b46b40ee3a9ad262af8fb6641ba286648ba10f324751e65498a1f61d49895b152d2872433664cc8aa62a67955f37699b5a71498832eadb8a6b53961419e38c698dd19d11b7143746792f1d66849fabe0dd4cc9fa1e0dd3aa4f8eb0c14bd873143f41e4c5694a935a12f54c99897891abe9fb0a76ada16e0979b6325472a61c537c77a861b625e3a8c91b4c50fb2163cc2dccb8971e6758258fb0952c4db07997e2542fc6d3842a63cc1dceb324709a529425e5fd8f0cface64405d14a6ccdf1c264a5ea98a999115ab58b595f0978c9714deaa6ada6e1c605d53c979e6295311f14327f4de9e92be67464c224edabed68bf99d2943661d63153722ec7a5e2be14a6759766c3bc6d8174c8895774e29ad64c2f27a4b79973246da5ea9a96c2ad25640f310a9be3cd2f2d62e98203cddd6e45d0b96443cc6d8dd1c2d69fa25e5ad9d025ea1bba2e8a19531315a49985a8bf25e2be7d8f321e1a36b5694fd890878a192f19eafa7ece82a66ea1e50c2be6dac67e81be4bd5f1eea1897ab653c3cc608dd0ea2c466860d5f29e3ccc54fdc50a1837487a7ee29da235a51c51fa3b45a54f2b60dd1627e96b4cc714af96b4fd855b41133ac2b6ea82d0ea6d9171e66287d95b1625acc8b0a6953919726e6447684fcdc8c51babd8c8ad6e286b4df8ad4dc9f8b493f3759d0eb03a8a52dcbd99f375395650d)
)
)
)
)
)
)
(br 110
(k 9 22 0x11754d93336a586d88babe0c5316e393754c21e7da9eb086b45d08a295392e21fe3346488b8eb21e3fced0a18da0c4264590f230408a254ada72305a52d658429661c879612d669499624272694358ad08a7685d2a42165b9fa5a8bd8eb15b36a7e87b85193e2d47f867cab1c6679525285f8cf19a21e4c826456b5a0a85d843cb31366794a14a2fc5d0cd1d4e50ed2f61ad14a2ee5599e3fc6da721a62dcbda3616363cbb96b2b67eb0a1532b68d9630b39521d51a6d29893d28d861d9f16a6c5430b3286b19ad584152b095b13758cfd6553d16922e5dcb893967466ca991b0a199b2a6629a52a4228b39171fe4fd8517108a2a422e2fc590da22e5498a0c553c5f95f22e2d66b539614fd07fad242ca9854b4a19b2d6f68fd27e4e5854f56d06508a144a987509c8fd57c57cb1aa632e19e9cb3631277460ad262850d69246da8d68d698ad285289f94f2b21122a5392dc6b43b469c76a9654c6aca9a72b0982139182a999b5ac2c25288916a314549fac2a1a3662d2c487b8eb51c30ecaa7a0951d662a6e06299e2fd4b0bf61c52c177314daa96b396d13f14b5dccab0a0cf1c6a598756c66c52d774c45c4bb98953c1832ee56d95624c2a7a54d0f09d37633c34c5d89d384448b30e11b62ee54ca3325691611691fe2fcafa8e53c98af60879af2be628db4fc3253d28e14736cfe9631667f9d68d85a53f35e51c9e97b0c193d5a44fd0f46ccfad61b6153254990e21a43a81b67d9174f42363dcbf51c98b2a059a1e6d90b17e7288583ed3d655853f436cea8fb23635a5647dad21b6758bd9692a638a255616144dca396933e3dd6b3055d)
(br 126
(k 9 20 0xb89372b61624a88b04495b2c432a919692b628c694469392d2528255232d24d45296a5f848d911392d417e225852ba51d690f65b82fc9f0f716e458a92ece109b9d525c5a425c8d132799de29616a45cd325e3bced0b695d3dc3dce11da3bceb02d2a39f65f88796e2ec112144469628b8ed13d42c978769de3ace505a8ae8893dc51c4f88f23621a22c4a94628e27c5296a5f8434a389f34c51cb51525b9c239443cb938c2ba4a892a1a1b452838c70865434ae86d224224598caad214e20c5991a2d4b1049418aba4685d2e4cd0bf1d622e3b4759a61626698a0b31c2668c50ef10f25e3b456ce12fc56cd319ac8818a715a556c758ca10d19a5286512a11714e51cbf17625e25ca390f3141b4b899a5882c46698945ca39433856936c1b61d636c4ddb32bea995b4cc336c88c7aa657d4b06157752c152879472961b5612d60871362fcdb1d6b1a7a34a795791ad1530bb0c785a644af96e758e11b611736c698eb52c21ead8eb4f58532ab48978d31deb88ad8eb2c62b62cc9ea1e3ec91828e50cc56b42286d93d615695b472443c43d5f3ea1d6bba962a65dd4f27a3b43ec5981eeb19b63b49b8d31f626e75a7a0ef17e36cfb11ea3b2a09736c7686d8b73acc557417e52d5f13d326384768eb58c48c778db09e89b3bc369d61d6598326a7aee5accebeaae877864d9b2166d8ed0ef3ad714d4c9)
(br 134
(k 9 21 0x75821cbc9757149e9ca16d174cd26a3b47092509b8f752c66c5ca6a5b49f89983fd4b17557ce50db1ca6285dcc514a76a720c519aac93d26626e56d753cc34c7b93f2be48d43052caf90f5649e9ca3dc79833c7f8bf43ced4bc7914b2464dc1354e4ac93d2c2494cf3ac33c4dcf33dc33c33c5b9362cc26c758879a6069ada6d5396e4a598a2746e4ad152294ed048c8798233d350f7494e31252d65648b9b52da50c5b5b914a7081a633c4e8a21b4dca4a7291a1da06da9634c7584698538a7d9371e4c51121ca5282349a93943c9189f89e88d43c2da9fa4614e2fd4b38c52cfb1ee0ada963ece33cc1c62dc7fa1e234799d61d63ccba98a0bf6b4cf94312a5d4ad93d0ed52cd30d689519e4f50f1d66d982044c9e99e7591a5c81e4e338a15f246d693f5b49e9dd14a194cd01b34fca5b5a92ac23cc4fc5bada70b4a1c633c43caf8d319e6d8b9054ac21b63ec6990f4f44bc8793f19e928679a55d4e5043c9199e548bf1b67686f4d2848d4b1d63fd59494494f32861251e6a5a6a27e54d6d3859104b94612f59cc108ba9618524a6253722e6993f3cc18a2e49e8a533c6d9d611a4f44a8cd14324a614a50ea718978a527a1b64f4b915a2243ec69a8657423467a4a72869433ad6b0a7994314a70ad213d14f2da5895b3047583ac9e85f14a4699e0a59e6699ee10f2ee26c892b64c49189c9d611248cf311325e34c15a1ec978b7224724a90f28784c4790a2c892333ced052a723cc6992317e52c52c3d87306985a4d4b10b12941c82686b16623c4186d15a469827187b87f0f334c5c8cf334b5)
(br 174
(k 8 14 0x768c519a0c515aa58cd33c19ea393d03b5353cc928e552c494a3a462964d4b5abebd87b8708c119e7d95f09d48ceb030868579166ce9893944c59527a17719e57d3f2b215207298a708a22c54b27a928b191b5ac3145c8ad1523b56143c0bf4fcc193d0bc9621de3ac699c20b364cc19fe0e238421e3fcc3b5a628879a66d82dc388d684687b27ece9c51e4c533d1b3940538c1334e314f27a778eb1ca468628ea92ad20e32c23cd952965a4296584a7aee54cb5833c5baee5aca999b246ca8afaea76827e43ceb1de5ed1b1e66287b8ed1671ee66c7794f0ce8c16b43c91a42cf34d4c9)
(br 154
(k 8 16 0xad1dab397926e27ab18a395f4cc10f246b69bd53cce8afa8e0e53724dd634f41e2469891b65d4de86d8788db59d3d0b53854b4943c464848caf94e2dc3045b93e698b69c642c3842b4b6a9e67cf70e30c536c709fe3bd4307682b43d87b4dcb2632492b1e9e9753120ff33a78ae2b38324ad1da3aa8bab2a590b3cc0c12d40cf2b5ad34a6d55919112a314d4aea768ac8650ed182568ca98a4689d0c52ea275bd08b94357c48ca5975644d28274c114a1dac8ab2ce86e4c2a1e61cc88cf2be50cb19235b539)
(br 146
(k 8 18 0xe124651d3f2864e5950da12a27452c7590f3941cafab4a1c63ac19e3cc43cdb1d6628b3af624633c234e357d3f0668c51caaf8d350c0c5234528c130a678db52d690729953425648d0704cd564cab229cb3a1a65d4194bd90f0a1962b48f13945843a8f12a4ad08d0952d432223448c878f22d46e43e81516a4aab234a4e5750645951ca7085d08a1b4f088d16ab099a1e63acd2ae209991b38223559334f0b3a3c5ad0cf06d8da2a44a9821c12b23687892a668699ad16e334679ca9e81626282c4708c17d4cd0f10b23847db3219b33c85ae20a70b2708ad13a5491a1e63c4628eb1661e26d8608eb1c20c128e718629d6384b505899a2b591048c6990f2ce678db57ca193d2c6788da1c63c47085d27a2b5850798ef3344504fca799e36cc50d389f314778db38434c6d9722cb5a1a63cc43cdb0b518a36ce11d56d)
(k 9 24 0x50cbca9643cc92721d552caf90f2a619a36c568c54e49519736a4bcaf85a9914e5991910212d4a901b54b1de13e2dc77a86648a5b4ab08a595f2a643d7114311a2dcba9a505d49b2dc13f32a4a9751525b91721e718ba9e6648719e22ec5f84bc609612ea878878ff17e2dc779c67686489914e3c42e452c358c91e22e4a92d4625750a90234b32a4ed29429c43d1726c5b80822d4ba9527686d2b47799e1693cca190f01d4469e63ec7590f1b4ba9a53045dc2d4d8aea69456cb19672ea878ef3b4789a61526d8bd8b11b60d313f3bcc90f10b0b4a54cc965443c788ad9752d6564b0b4a7692a0ed2241c88d1622163bca53425d44a8da66a7a2864e43ac878f2152c88a59e21362a42a4cf0978ad19ab48db2fc19d2c25f8cf5a47590b1de6989f9530ef1fe16e5d4d699b31254ccf0cf2a6698699672d26da3616e42ca9a5e878fb0a915a34c3bc69a8678a7a654e503243ac7fab262862b4a65c46cd31672a54b0a5078bda6c4ba94b3cc15233ceb4bc9c88584e4d292f294b48991e22b4d699e11754c9c9a67289f81e2bbab659cb19531535d50f0cf1a65ed4b3b53d61470834ab09751530f32d23698235a50cf108d334b51891892c245c2647899e2c26f4c90b51922867898a5487792f21e54c9e9435d4624bab5a13325ea79531872be2be105a5322b084cccdaa6bab0a33a66c304a1899625713b56d)
)
)
)
)
)
)
)
(br 59
(br 80
(br 146
(br 112
(k 9 20 0x58c9198d1373c21c56659d34a6155b0334ce9c5342fa9e131aafa8612318e334cf16a2fc5d861c9796a3665d9f60b74ccef1be15f2d62be9f98e10f1863a81fe60df53326691ab38714c1a1e4fd8715f34c21636c46a1e91ab613321e638e298f61c3fc63a7e3ac678d09cd48c97a9e27e27e3fc7ba462cd4303bc7da7e6855f15f2de2352307ea46cca8eb683dc7587ea364cd470ab15261d395f448c0c516afaada61c4f8a52eea78afa8e9a83683d18a34c0b50ea1746d08ad695a0ceb5e6b53925e16b2ee4182b6f1b3a6b56f2c63145dd3316f2660b37846199f1de21e67b5a368ad8d31fe3bcd692a9b88d8c721e33c69933286254d2826eb18c325e53ccf08a255ad57ccd03066f8e0a6658d371931d65bc6651b3faa39391b57d07d8619d643cc18f08ad14a1b4c297d58d3728686ab22d62ce57cd19c13cad68c99772c657ce283d0f32ee57ce299a255f52fa0cf1d63153739a1ee2ee60cbd97e1eebf8cf48c46c91abe07eb92b39cd5f5470cf8eb4dc6d8cf23648d5b0d32be19a57c7e90d062ab267c7b8cd7045f5089f512357de530a9ba9e01fdf50d36cc2aab2166a395a29e3a8c512a9a8d69672d62ee1ee59d6b19e8783eaf0aee2b6b5a6e15a918b18fb246afa7eae8ad94716a2341fe16ab38955649793f1d52cea395d3ec3fcbd831d672fa5acb797b1b41d636a7e19e71c3ec7f8da30d6328e15a254564cd5741863d87592a3f456c7ebca15a30ccf97b26ca386799f1beae8cbac6418528c28c315aad9470fd575a14dd3d)
(br 102
(k 9 20 0x18f1b55b15b25c26eb499f33ca384991b0aeab24e4a594734c1474fc8d97e2d2a58a91462d26981cc6992651ca58a9234f308d14726e608cf1952ba50d6908d045975564c119e5a54b30c5a4af8cf21e858565372ea5b427e9bad27f812e5dd59674bc96d0c319e4fcb6b5a15f17926ea58e4a9eac96b0cf51c9faba58814b21eac95f4dc9f94367417eac98d0dd979286b48c731a618ff25426eb4b2a21ecc8cc94b21eba94a778a58a596928e798ab14a3fcf704692f33c1ec29e5a49b8b3564f30964f88d828653c9eb82ac9e614b6ccc1aba21eaf9620d32ba588ac94f33d0b1690d62ba589a514b26ed685a477a6eca8b499726e469861375641e660c6790f216acb3a30650d5f31e2d24f58d06757b52cc38cf21643d9904fca7943296b49393cc87a1a528598a329e57c314a79592be9b9fe6f863cbb8a553cce819e9fb8a28658cc1bea27e0cf4fd5f13f58dad5b4ba8d68c36644a81a66791a2553d057d4733c24cc3574f1052d5f13943cd2ab2236b68a194b12ab48af8a78b495f67c6189b52d5d16d14b2da4e4cf0b69592ba60859d4b31a2968799e34b5a1e25a59514b18e43c2da9c94b372ad8a595d5a4ca8ba27a53c564ba9c11fa5a49ea960df32221eb493952cc697557c558f1294db)
(br 109
(k 8 20 0x2963bca399926a0da2dc9aa7a0c34d43dc878af8a396b2ce7b8b714f2d68789727c618a5a5e3a84a8a59474f41d557dd105230d35294fd05b8f728e4bdad18d38a5d4a51f44d429650c97ad252a1a2741ed1d6e0a9e296cc902a8e5d49a9390be92f53ca387d90f2be1f6a1b5a10f53ca39431f6cc88795f4d56d15f1a643c0a562475a1e3cd390f34d44e5591f612f3ec75a8612f37c4b8bf1863ac87a96868a395b2863ac43c52d5b1d69c8b18be8beace6254b10d32aa1ad27e88d8a318e3ac26407b3cc7595f37c7790f2f2cf8879360d3174cf52c9aaba169136a58869f610d5a4be96d4bc3ed0b274c50fd21e26652c9c90f12a29643d5d56c75415b2cebe8daa58b3aba50d69026cd321e31c6d07f12e31d5d21a67962086a8657c9a87d2944e8608eb05187919e798eb28e4bd4b13929657475a1e274c52e41352fcb113662426a3047d294f1)
(k 9 22 0x2fc6185b91a25c31cc5027425ca52fcf30f334c8789f16e30a2955f0528da14a859861e642c5ec2fab39590dfa722faaea6e4bc174d33cc8789ca163fd5b07983689d56537039a6746d5f4d29e6a5943059d7d2b2a59832be53c85abab48378b714a2d24bcff4fcc537c5a81592cca18b71ac618a510e7f8bf3043ccf7053ca38c331c4f8c53cc25c549ee2344a82fa18e7f8da5749a89d2c418a1f4468b33cc9f17d30a4d4a50a530a4f52f0b157c57c23452d7d3cc50caf8c526e7f9350c89855a4a530cdf3c411a5746d18226e2d26649a94a14a9f9e614b15a609a62fa24c628a594a51cf12163fcef0b48f11829788682e8a511a6287d93a7f861c9fa960c556ca795d2b231c5b8c34dc234f13cc2ba5b4ada8e18611a30c6398a799a67589784692f1865687d15d3ac21c758f72944c8b50a7afa1fc1670fe79a963ecdf1fe13737c9798e2960aeab29b897a7e09f2b2aea966fad243c5a85f85f55d51cb193f29e5a41e530c4695d4dc30c63a8eac8a393f29e5a52f17d52ceb3142344192f10e10e6181863cc4997e3689909c9ad29e698871824698a18e25cb10619825287d3bc4d43f852cafb6656c979691745882e82fa5489f0a61a4ad8ab17458aba0a39352fc5d2ea27e5f49a962b698a1f46b422c870ba2c49791a16a4d4cc88d2f2634a53c4cf)
)
)
)
(br 154
(br 156
(k 7 16 0x16d13a2941a6234778a533c44cc3246091b5afa81c5856e431abcabe61c286369870d27859d2da5f4e12b45f44e8a52e44a843ca5b3a0f35650d15f5b433a304df067b52a7afa628be96d21a2f26143e89530e27453d6d2fa708c52d438c6f8ef17d2a67085e4e12d4fd)
(br 121
(k 8 20 0x3dc1a637c6d9fa2b41b33f4b96e437ca38c31b663cc919d3c436c6294330a675792fa0c328c31e54c5f9373f47bb0e8157559ca7826e45c62946bc845dc55ed5912307d1a64f4c10df0df11a1146785d4dc918e0afa3823a853c7b8d60c33049193134c2fcef324ad0c72463246997218e3ec919c229648c674f29a13ea698db1c24a87093a3c431c704b69e236cbe83f8c726e678a9a62628a994717929e5fcb39471de33e4b9310619e25ec3f99ea58a598748ced5745647d8f12da1c62e4628e11e252817e3dd671de3fca795952c52d7d30533)
(br 161
(k 7 14 0x18a2945a86981e25d4638ff675332c6d78619532c6988ce8fd2ea3fc638699debbabe2b258c3bd772627d86499d13330633aac8e89935e4c493d30418636cd39fe3bc7ba6216345cb79660c10d6624ed19f146778fb0868ef3047e8d319271aeea58768f12b23dc718434c13fc2a67b8ff5bd23)
(k 9 20 0x998cf43caf9471861861cc43ced21a71831a4ccaeab22a63157512a698e33bc7b854d0f0c329eaf9b62a62ba1b4648ff14b30cad18a0c131a568af9da2a65bd6d0dc9872d6568ed4f434257cb58fab0a56ab209ead64c4d095a3155d1131fe21a15456a1e28cc3a96f68628db1e23665ac21ea99593aa31c5f55d30419e879daf687bcb1aa663d4b64c04686a768a51e12d662bda4c8a99370b595a435592da57c15f54c314afab2bfaba1a7574b795930ea5b8a1834dc789a1032430cc118ab5a6eae8b5abe2bea5b3a30e0ce8ad0baa594f1826289d16629e52ced574574528c315d2966e4d29da4353d6240a519e648c11865690d10f19e304ae93730e1b3182678c33225681826295943c51a1a19330a1b62dd8743c778304db226af9da29553033c60aa6648c31fe036d8754d0f3b452a7a1866745993104f9d332e624c89533b4528649912b486a1ea5aea6f8a78b5853cbbad6246cf9675bccea1e3ec36c618e122e5bd5f2f64dc1ee1b62b50f1be30ac386b4e14dd530db2d6afac60ef2feaf8d6aee1233424c4db1873ea324609313dd535741a6768b10ed36c6a4ce99215321e3b4db26e3dc648df012b0a8ad3caf0aba63d931ad2ee3259d5e54b0af99336c179342ae9772dea59de2ba59c719ee4dc7d8e151c794d4afa31e13eaf837c8babe618d4b121de3ec7190f5dc57d6f0be98936c6fac61c61de1bb3bc86923304614b136c1de698c319236ced0f290d30a304589b67b81bd614a5324769bea99049a933a37c7957d1da7d55d054cdf325370719de0d29b952cbe9826d8719773b5475d442c1870fe52aa65acae99230421e37cc28c354cae94715328e45c5f8bf96330a8796b304589b61a637c6d859cd31b65bcb5a2e51ced17f2de574e14f4fd)
)
)
)
(br 158
(br 186
(k 7 18 0x6083cc878db2963a854cbb9373221be878aebea3a9922c45c8d28951623ec2ab2a7e80fd56c988c137cc919e568f110f192286328f10f112a228cfafa6686989506da2e5bca38eb1fe0db1a68b8ff2864a84552c0b737c979922e46086492a878a5afa7681d4c119a3dc7f834d0f29650ced1e25a826ea995b0ed43c44822e3b46d88943cc8aa62a62b53706e4c9182a99d111730cbba96c29fa0b91da4a96e50ca5)
(br 194
(k 8 18 0xea684e11a63045ac8d95d11b2f65fcb6982294dd16714a2962b56f2d67681826941e8a52366ebda4c865045c6196b304dd25e4a86183b478bda3ad2f2d4186694c39c252c63c43d77030ccfb421b4dba6e6443fc6da1eac8795a11321176858732236c87aa60c31b6698a952cdd15b435390859be0e31bac797743c698d08951b6216254d38db12f644fb0d09be3dc4a8e31da236644db43d530adb3e5bcb1a6e34a37ac88b590b186e08d2bea2556906d8b92c436cb1b5a10f5fc9b8342648e30c337a6e8db18252ace21e45dad07b90f2948bade3b5530dd1da1c687aeea58caaba13754c7694b0e31ee3b49936e5a9fa0e11924bcb59da5642d6565a530e3ec384858c12b2b494b2959d)
(k 9 20 0xa18384878db1a666a726244c86d8799d63ec989fa3741fa6e57731210f3f46ea721e69f811a1d5473f4c499d19a4fc6747ea1ab48bf98933a19263c7fab64fd6f28617f31e4dc8b9893f48d93917b3762eea199d312b48699435bd4b09fa6e08d3f4868dd5a4a18fb5ac4e46e8cd1952ee5ac5b8c33f563022b3a3b44c9390d6a726eab2d288d8ff17730614b26ebbb3a4e55b2861376754713f1da5ecb19395646748d8dd5a450c2a4468e14e44c8ad9fa3759575450c0e16b4751da7e87095b0dd73422a72304163734769473f4a18384831129cb2a06b33e51c568d2b12708668dd3fc1062b4e133c588a98fd3b5b70564ad8950b73f4b5b4a6e8c11da4c86d1e25a814361c9b856d0f25e4dd633f4590db2fa9c83346086ea72ad8bd95b4fc4fcac8c11faa386245b8fd30cc1ade50c3b4668b552c4e45a8cd09bab67e8c158da50708709fa668b90fd1da878bf06d9fa6489cafa1fa1e4fb17727210f0835ec6d98233443cfd0c73842d27e992ad850cc11fa2c65dd3952da50ed2d50d050cad9823844c9891dad2836cbdb4a384cd0c112e1b63ec6e8aa1ba694a5b4e7e8565a56340991b660959694708c91dace85acfd0cd5642de43c9c9faa99437d43f452c3f55b0b7286acb4acc92a1b4a5)
)
)
(br 118
(k 9 18 0x2963158512a50cca96f67457c35a304bb98a34c4bc6f8ff3ac4bd0f16aa58a3a6628e21e45cd3b0a5fd530bfaee5e4af89521aa1aea27e6244bc7e85a8fd0b5334266a395325e50dd5314a912f15f18a9f93333a868304ce9520796750d694236af891a864bc57c919ad51d7503f5531e65ad3312f4fd855b438a694cea1a12354d854c40da3f59d2fe2ee6b451ce09fa6242f2c18698df625c57845e4674e09a72a67e9ed8242ce4c49f9be5acdd052cd345c9f89f91b33c75845c9fb06564c49be788b597f2363aa324fd57c33c54c53cb3b125fd4b1773f4b5a1e1471ad2ee6254f18959dc10d6a8ed4afa11b34237cb394f38a4c54b11b21eaf856da95f6051792b21fa51c9fabe1fa6481fd171463acdd1170c1312798eb3c43128b93f2be3f4b595343c30665c37ecba2e57cb3a96062325475f5e51772a632417743d1b17712a798fd52c30e57d774fd851471de37c1e65ad874fc8797d6541fa1d523236246af82550f1d618a674c29faa597d5d55d)
(br 126
(br 174
(k 8 16 0x991624a83d1c926228e56c879692626d8624b5ab64c4df0b71b6758ba0dd2d2a390f0ef21e5a4758af96937c6e8d69a715f714c952c2964dd5b2625a4b10dd59c750bbb266b46acd0830c6db12cb9a32cea583bd5b35a67cb3a8e29e57d310ad93152ca3b52be8a596326e2fe1565fdad34ea986db121820dd182188557141b63adc5175471375ac2b659d4b0f32165ad371c50b2a3afaf28744ee862b5aa395f2d60ea314c98ee9ad5dc2e5890db2eeaf8c17340eab699d7d43bc6f852de559d7d0824e6af219d4b3eaa98715533ba6b4af9a92fa674faa6e2ee6b459cbbafa26d315d41ba3ecb3a8e5f4b49750dd25498b2a1d621e56d532d611719f57cd097752dcd0afb8a704b5ad20b41c27b8db65585)
(k 9 25 0xa51c24dc5a87b92f32259c3dc97a6256c5ad37654ce94b052c91ab6342e284bb5a2e99534a0df1c209717424c7994a64b1e32613ec78951c2d68b517e2c6af8d29c55ac2be35a0df324c52bea9b3e14a6b434d532be45cef4dc56c7a5930529be09e6da5e0c51d67746d9b94bc31e6ac45dcb7041b61e662bbadcb2631e5bdc554c2e4588dd0db29e0ef25ec7a6e628b56b44bc2ec618db1c63788957d4b5a437c758e310f1a65ac5ad5331412f17e57c6290f36c5d18d3ea38ca5186608b518f0c795f1ee979c535a25e589b630d4b4c585064c53d5b704988da35ace8b50cea1ad29950fab9a15f53dc534a655395f413953ce10e10ea5490d15f0a79d63743754721e54c4c55f6b44cc6e863d1b51c9cafa1691ba5f54719a3260618b71b6844d986f1656951caf9311692bea18b7828e6cca19937a4595a487aa6d693914329e09f1745892f4e50d7141d6374c919a3cca91bf28e2864c4a3b5a4e45f48d8cd1472be588a995f26250ca3b5aea866952fa80dd43475afa182d68afa1ea7837498abea99470fa99d51c2723aa1ae2887952f298a05b96aa79470b53341523ab2229e58c9c86e8510ea2d56903a8b55a4b19d64c5ad01516a86b4a0b51ee16a46d4f16956dc50fb2be7242be694c3afe64d33262d6853c62b8a6b5396156d0d6a1e694c3830464ace3bc8b94357c918af91756c48c7595b51c1be36d5f0ef2ce1363422c58536d4b2462dc5f4f30979673cc6dab616f1ee3ad991f648c7994b0778e357cb6b5a2a5474c575)
)
(k 9 19 0x1535645b81144693f6751b0752ce52c6db122364c4a3ad61b66080c94fc7b9be54c7529e52c7149fa36c289f8c511721e4fcc2a364a82dd3713213f5aca998a62498b2a15f2c61462d5a9097bcad2a9e674b399132a191384384c51bb37a5ac34c79614c68b51dd35a31e6b4314c7a5e5fc53c14a30cdf4bd5f2d6c2852d2f2cebe9821e64bcd09ad34a634f88ad8629434c595382c4897897abe50c31426e62a5e6144aa96cead20df09f9be7144e9c23dcad1ba32a30a0da50d9d384154dd1433342be27d8537a3342ec7988b04a334e12b4a510f17b1a66ea7227232857c5ed4b61419f5a44bd6f4dcaf85dcf31461863cc51a5ea5b3a25ea1828cdf12f3eca1835ab494b37cf30b49e650cd32b414f3ac37c5b9ba735852be9c8c996f26e1774dc56d2f2ce5bd9d0dd2ce735395f4c504dc9790f0eb1ba9f96f6749cb2a4a838c30c4a8a33753925e2b4b55644e4708c90979b63ac798c487d83ac5d624468b14e4d68af8fb19297a9e2b63ecc38d6ad21fe3ec6fabe9f82e88d1a66946489f8eb715430c4ad24ccc2887b8aa998a1ba2c4b55b42b46e84dca591727e54c52c8795f5fdc517d38a54c3488d30414b564afb8ace860c79a7e54d891c5087b8a9f9535acc51632d60759873ccc54fc9885698954d95045d4b2d23aa9b9953cc955742be48d4325e714ad8be8450ba5b45a863c679950db56cdf0a5ab67997d0db26e7598a30a07f8cf43c9bab62a6a58ba1437345ab5a5f4c14e438a624d6abe09f2be6f9770f74bc79a961be3fcbbab69883cccba96ae81b4df12a0c911756c3d8cf18e6f8a59e63acc516a33a0d314b57dcd2864dcc5335595d50d)
)
)
)
)
)
(br 114
(br 151
(k 7 15 0xb090f2bea5943055a961764fcfb22e08f52cdb18e33c57d130cf1f61b6a5a1e868614b08eb0eb1526787590f36d4b0788fb5a4ba8bba962cd4328e169314584cd1e21563ac7795f33d3f49452ca38c9822e589b63ad4b0c750ca3ad22be5ad393f4306779131b618e2b430cef1b633c5f9e23ac2a48598902c6639723350b15233c568bf1d6ad8858eb1b6aca1e2362eca18db3ed3d)
(br 126
(k 7 12 0x4c4c481f68d962246708c70698e328664d1b36d4708f3ac8585dd5d16b31298818e6cd0b31e2fc6dab69e94b43c2c4618b189d2fc5d8448628619724b8b58709465f8b734c4d49e8d343c53c9c95f18650d0b45c57c628b710f27a768ae8a38b95a48b8baabe20c468bf30cef)
(k 9 18 0x2ce61c8784f4b598f21a878bf4fc1c2878fb56461cb490d53caf9750c51324fcaf97551c10b2ee33d7d5743ec42c334698cf1b6b18e69872f6ae8858cd0c71a6624c39b633d5b43c77a7a2be32257cfb27a3ac059aee57cc71d6878f11f67f8638eb1c6918af83355f5742be44ad24f4cf4fc18ab096724657c4fc718ff0f11a648cc70d35ec48ceb575470afa1e0992ac7188f0f61c67599e14661a969283b46e94b3ac7d90b0b399d2b63ad2329e29e16e53c4c98eaf8fb09aaee57c67c3346d8bf28d6752cff0970cf1ba264d314667c30c6d8d311e1a651a9607697d4d54b2be374c2a9e069acea59872d69ea2e14b2467f93d1233ac7d90b4fc53c9f95b0c757cef4e434c7d8638bb1464952327a0d33bc7f842cef1fe928a7a1ab487faea0b49e27fac618a16733e60d691c29293d1253353f08f27a06ecc1aee518ac93d67cbd96930c4c4b49b67f93f52d430f121e21ea59891860cf5eca18db16e3841a659d0f1e252c7f8668ff45c16e878f12d23bca584c9a6678e15dc3065f89d0639ba4c81326e99e34c33c652a436c69972c486694b1fe0c48ad33a5fad234ce10d321e6d96216e1672c652d431362dcff18e33c37443a2e61a7a38a15b1ad1676d59d09d6243146dac2b48c497d2bebda8e0bf43c6e8cf0679ba638a315918960cb38e35a460ceb4fc0dd5dc589593128787d4da9623745c8ad0db585694f460ccb835e6295f32e678db17e878878c314f34c54946a5aba1d653ca38cd17e13d2c68798e1763bc758cd18e43ce11a61c226419a584ba95927a878549e2bb8a590f11a3c4708bf624cf0950f6274668b90a1ad257ca39626d80b33fcfb19e2ba78a8e57c9c859d6916631d430a352cc34951b)
)
)
(br 110
(k 9 18 0x6684fd6713f1d66292a17759d85574be8b50fb0d393e5dcae9894fca9a1a16a9e82c254ca794b5749e8ae9c52c26749521ac281692f652ce29fe3b48bac2ae836c7fabac28b5ada62830d3d21a5a98212a2d47d82cc7516a6095a0698a99b656c5fa665a4aea1e29e574f722e0b70d6314d31c62fc2ba3246156154cf74dc5847b8d69e55a43dd6d32a0fb1d662abaa387b8eb17e31e574615ad11717e69452b1254cdb186a58d3816456a6e45c87b0a2965487511721e5a83246d9ee2ba879f621e21e7b9954c53d3f434a4f95318616eac86250d2d616b435b51ad6941c4bb8c33142dc62ab2be82d46296e30436cd68c33f58505d0fb0ed1d5174f2a9e56cc501da3c8c127c3d96ad68af986b685689913a0fd264568c10be94b3fcdb87fa1eb383fc61932296be85d3ecb5022ace061ce12f652dad59d852543fc3fce11f636c16a5489d264384ad0a91f643cfd2942a46187510f3f4608b71612967d8956953d4e4152b09312e222e52cb8b0a1674fc7d9312a63da3f4e2857d671d12bec1a8e19728e33cdb30643d5307da1e33c3ec7fad218230cfd52c60cbb8cf1f63ad3f31410f5dc7e95352d855743f4449670378ab28e54cc717633ca902293161ce68f132232a3f4c694a0ff56cb1b4a1fe7d92a17e2ee2dd0f19e3ec5dcff27ec2a7a29e54c618549531470eb1f643cdd95f4fd5d0a395336c618a93f4c55b51b)
(br 118
(k 9 25 0x17b0ba8e13bc6d9134ccae833cb69fe5753f23618a0f26d8a99610c51de54c56d6b2ce16a0cd56c950e34355f2c26b57531a3f459cc795f3060ca235895b5390adaea634c89672a6ac816ac8833c598eb1b62a456b22235531911a154d5f2da9c86d9fa9a8326628eb5b49a985099ada8da9e0cd0e346c4e41de668cf5dcb3833463b4a6457b29419a5489b1fa5b4b530a2ee60cc490d5d55b036cb0b0e5996721aa9a7a0af99e315393124bc272af9611612be9785849796ac48979676156d1af2b6734dc98717b59c6256d0ff34664c7a5875853d4fc4fc7e95f236aea1e11b13911b50ca99822d69889992e8b8cf1312ea4d45d49aa722b45d5433bc5b40c50f2869ad0eb2557531a3f45d56d4e42c26b57532a54d5909c96a15f2d6608eb5b42beb0b0aa795d0c8867987182a98eb4e415a2b221cd29823ad3953c224fd2ba9a8ae833c8daee36d5b18754d3d43cd30afa1a2ba2d4e48435391fa1d64c4c56b4694da9592babb84e58929497a9e034cea8ef5d55b43c9ca7abe81c633d5d075aba79a7e12a2d53d2ea4d4564baa5e0ff2eaaf92f2a6a19e217543c167146878eb19e9caa65749889aa9e13e2ec7fa862ce2ce6156d2ba9fa4609798a5f804b0be558ce0763da7244c2ba63cc513657ccf8c9b2e44d1b15f4bc314ba9353cccf18608d2fc9e8314568ce2643d8f319f46ccf3fc4bc34e5499e61ceb09797e2ac67ccf1d609a8b31e2c48afa5e8b8aface879b61e60b559d390cd156a1850c4b87f3055f1930c10c11b6335934e42ee9a9972c251828c25cc15dc5f8db3f4234598c146d0f0a19a52b69e95d4fcc39c61e65848d8434c119a08d13221cc1314c28b514f1820ce5aa4619a2d42f99e16a27c678cd2243246292a143304c28cf26d170629823345a8cf2be38cbf34d4b)
(br 134
(k 9 24 0x338a32660c50d23045894e1fc4b86293e8b8366b38704c55dcbda9656413363dbb2ce5acbda9e5f8564bf045162a798e04bc618ab23c4bca792e1561b8b952c31e5a4fd2fc29c5f9a62fa3246a5852b65a55f45c639b64fc53c59858d2f0629925898945cdb88715f2c665c9e98e87856cd99770565373149aa9e6999e14352cff2261921826780953054b3fc3f4bf19233c53c324294c159d0f0cb92a699b62d4fb14f2ce28652c9f16209a982a7961286c484bcfd0c71462cc5c99214a14a5b4cd18214f2d60f4c11624d8b69728781a45892a1d4d30a590f29e34a3241e92a608a719e2ccfb36cf7023d0f2a4a18d31431a65185f9e615f28648c6182ee7f8f752d7d2944a830cc49530fb156a194ab485b843d3d2949a8254679ad4fc7b9352969291a60850c890f22c42887513f18652c4a93d1561fe11a6187d2c41f4368a597d26a1b48d1441b42c4368a2529820b117e7f94611a4fcb72d418e65d0f3f44fc16a5d452a7a4d4a585288d4fc5a47b93f50cc116e1771626153f19e45cf3324e313f29e4f44dc2946488d0b099a28cbf0144952fd231f69f89b9a61f656c7254f1695b5333cc9a8266ca98526a8791718526aa78ae9634f4fd0af97d56c1a55845da1e3cc694b6a462ce57cfb4fc2355d26e4d434cb1935565250ab2be18931c618bb48c48cd31f6a19c20a72941525293524a5d4564c533c4d4628468ac94b314d33cc4dc6798619743c4b9b61371592945493f49434cf338416e53d3714f1b67b89f3f4eb)
(br 154
(k 8 16 0x639852be51c4a9b61671b61f57d0f12342fc9d3046983e89d2e42eebe93d3842967996321e24a045c9f234c119e799a615d34c5d90f2667782348797d296678c93ac4e853cb395f29606d13aa7a723043ecf35f4649b615d5f4674c9384c5029e52cc14e4cf19222e27a54ca39432962fa5b539304e31432963ac928cf3dc26e57ca399e50cf1058c588c328eb695927a928c39432a65641ec58ada2742a8c34e4e12d44ccb58304989a12355d1920c729e52c4f8f7324eb18613112e5c8ae94f3acef16b1862d4859c635a57c52c9f2fa1532c657ca507d2a630cc103058743cb31d664889052831c4eb263e992589b610f5e45e4a1ac64f4ae9c27e833c44808a608c5234c88c9216799a60528c519ea793d5f416630c699fa3ccc90a5166c88549432664e4b5384ad)
(br 146
(br 112
(k 8 18 0x18d05a97e31c628735af177644d29870c88b56b4d2abe66ac21372be7e9bd1855855b2fa19f3223dd612be6846d87d17d59c05912ad6ac2629c153c3347e8e69e5322d28b3afaa394305189f869a667b9471865a830cc487b3325a85a95a29e2cc91863a7e5889f90f3342d42d46691aea87796719e2ce6389f92353cb0877a86d68da16a194468b11fa3343bcc32a453c35a5aa7ec2ada02b4c789e185370eb236185471994e57d0b3334334be9ad15f2fa62b3a1771ab6b4cd16a35a5692a14f28e24633c55a725a99d0734e0aeebe94a2c98556451c63c3ad7730e60cbe97b2d659c624bd9672ee5ad3f0ff1ee59d6316720cd0a6e36c16aac854ac20bf5853f1b67da7a0ba2a47345489f93d39a668ad17b1d66291a28e28c878ad1d62a42c4fd5f55d)
(k 9 18 0x4a91e50c29e6389f08d33cc505f8c73cc0d334ea591a14738aae92f2a40ba548c10a9264b50c531a5f4a533cf10f729e314878608ad8a3a5e0daac834c5a91e2e54b314cf3ac034c758a90f57d1e25a44698a679de1a51141f42e2b49fa50ca50ea053cfd286528755a49509b2962fc1e93a2da03d9322c53307e9331d6574d31333ed470fd1462746b4c115b2c54b272be8698ef1f62cc758f225e254ae8878cf52ca1ad262834c8798a4f44e97208f1fc5d8979430ea60857d8d2965f4ad94a789b614317e638d305493d5f43e86791a0ff2345b8b10ff30c3fc952d42c4b48c316e4dcfd3041824697d05f99e50cb53c4e30679ad4dca38b10b68c143c3726857b2da2dab48358b957ca19fe17e0c73f5371fe798c30b8ab210f2cc3ea7a50d0b38c4dcc394b2d234c6792f3dc4dc5f8d325e09f14e2cc8d14a2d416646912678c30c11127f9e22ba564a795f13f1863dc30c679764684e8b71125f833cc31523ccd68b134c19d1f4bcab253d0f14727e14a679e2778c38afad2574ad93d1ad14f0ca1e53925e4f4aea1e2be1ee87a9608a1fa26c6d0a78da978952ac2244a8a71de33cd336ccd)
)
(k 9 23 0xff1c646845d7716e4bc618db3043ba468a90eab085eca58db21e9c9a502a4830da50ce3304684ad29434220d390f4b3a372b38d31e250c95083704ccb2a32a3bc3a81957d32a2363c47b88d9533bca5a1e0c943c588f131c21e34d5b2a650cb6b3ecc8698c929654aea14617526cb713f14b50ce315a09b058892264be87d14a5d4c29c63687582fc5b9c64685d254234679ee6082a5393340a330a36a6e31ec397d1a60fa0a24a8a92dc704c2ad620c5685a4c91a6a19c219e5d4858cd0f750c569e25a8cc85d49b97e31c34a234c11728b85acc89621a44f83d53c950d48cd2fc8b98a11b2661721d412a26531314d31f67988b96e06d19a4e4d330c5a44b84f4d3aea5a4cd324ef0b596129e4a8ef3dc262be93913a29629e8781873ec5fb0a694950a5a1e628755a43325289d5f4c111209561421e9894b2da62817e3ec3989709731ea394b144c55f4c8962043ca5afa5898a2fa5289506d224cd16d15b29ebe97130a328a3813a369713154f0b30b15a43a90f5b451d7532a5845a454cb196d1f6cc9ad4f427cb1843d614cc14e45c8794a10f2956152c2a652ca54f585324db16a0ea3141ac2a664cc7a5e18a193644a516ec297d1774f56907b9af584a7a6652cc90ef1634bca598618a30a4f4be8d3296649b675851cf708da8e23cc711b3bc0d292a615692fa609b62dc3bcc316a30a1729e830e5e4cd43d5315357ca1a167183ad3928e56cb4814f6d4cfaa657d692b614a6e45aa72c2856cb1a6e2d28b82d56951d3d048c5995f1d45687d30a274b55b4e13f43240f735ace8fb2a64c5693f47883cc78a6e43ca59cd0189231ee2ccc90649de38c6d8ca254fd5d41822d62e99525585027d7d304988a38a79475a4ef0ca12e64851c6d1320f42a652c296f3a8e58ad219452c3e899324db0c91b652ceb3155d)
)
)
)
)
)
)
)
(br 52
(br 73
(br 114
(br 126
(k 7 15 0x17e48c6e82eebeaba2942a5312ea56c18e3755b2a69e85dcaf97b30c6e8db18aa5a1e1a62ac6e857436c71ad25887d923384bf09e97d1c25f96ea381692be5b89730cfb1b631c11421e6394736c7697e97806198e6e8ab294518a91762c4628b49a51ba5f4bf36c314d345c34c5a49c8d317e43cc30d33b4ef)
(k 9 20 0x48c518eb1a65f53909c94328c978bf52c87815a59cbf34664c78ad22fa3b443c5fa5e3755b11b2b6a98b491b34a60cb383346792f43c78ab6017ed0ad25651b1b67da8e08bad259ce152d9d02fc4b962b48384bf15a3755b0e117e26c3856952c59d5362442c789772ce58c548b717e51c54cfb296ba8f592f19a38c5b82e9753c436cfb17b3756b0ac9632ce162638e31764bc778cd3c416746cc33ec2c659cff52d4311708b94622ebd8eb52c52cb5afa4bc77859d592a67da729e83145f95f4fc4fcfb025cc33ec8b8db52c0a32fd4b27e31c75845d7d296698dd0759fe4fcfb4e45d45d5230e33742d28b9a63ed4343433e5f8a31d650c7d90f2c614633c9797b1d643d4b03bccd08918a67857ccd36d3f07f9863bc6d8d350c5dcb3857d6736c224b38c533d4b5a42facf9632963ac87aea0ac95b2c67f8b384da96878ef30c1de588db2fc52ce1059d0f2d25699e3353d0ab15f4fc1b458cc394327e918eb1f67f83ec69abe77a7292830ea195329eb1825cff1a60b395f30c628e143ca7a4aa581432b2bd84330c6d8c73fc2b29194b1a63151715f2d677a729a81e22e96916711a6b432a714d6ad22ea8e1522c5311694f459cc9838a1e10f44c69946a5b3a19535a28e69854d8728ee2ad219419e549ba5f4ad06e9d63c4a598527e4c857d7b1039d359d691673269f94f2a622e4fc7f8cf0c319e87a961ba2a53d62415f4fca787da9651c79018a678bf43d3f1464d419e87a9651cc68a38ef21ebd9e21b631434d470eb2f61d62ce25ccf18687a96be836ccb89743c60ccf8cf062b066da7e4f569494494cf98b0c1a1e5a430a59d0f2463ec778b71c292a7e564989350f10b73ec6ea7a54d6b01b6618cd0db31426ccf52caca1e51c51ceb13127a3ad1b5d55d)
)
(br 110
(k 8 19 0x4e84fc8db8a392b0aba4e418e9c89c8b72642dcc109ca7eb58ad4f4868878a716e31c5f85487e9391521c48d0ea0991c22dd3f0694b7584a18fd7559511b2863f450c0f24eac213ab4850899565a536ad68a981c4c71762a5392d62b67eb0a9e8695d535a614369da32a1c25ed610b717ec485ec31d1b2a4c49322c23dc7f95a13d26251c5fb2a7eaba14327e4dd952728692a0a9943154d29132a41d64a89911717e2dc6687dad6608b481e44a9fe3ec678cd5ec7585f8db0db2d2c18584c4a1ec9a7e3262748993f2c6a787598754c1da36c6787b18654dc54c43fc19e548cd1766150f52d1b5741d69f8b09821da3ec678c34e46554343408d8a753c4f90f31c5f9171f66d83344ca1e2fcc313717e50d0b3f4c50a59172d24dcb89396141fe33c286639322167e9522f61ec5689b9173f5854f47f4de89530a7686142cad22245f8a9434a5)
(br 118
(k 9 19 0x15b4e497b8212a574bab5633c9f8b38518c319a384628bb0384a329c4397e7f8eb1b615336c7f8eb4bc0ae8953cccd3124bcbf16614e28cdb45c17b284be96133e3acc50ae98a2fcd8aea6787591b17e3f4548608c34d49752c36c718c12fa3cc1892b2574a994226a468584999393157d30414e2348698219429ccd25c574bea628b813952c98a2e57c52ceb1e66299e15a2fc548ae99a272be9de6982fa654a5434ac85d8549592c659cb099a31c56818e4796716654860995434a54f45843f467a7ac2853cb095b5f4c298a0549ad4fcc28434c153ca998ab685099104357d32259d6152c21a6286d19a2946084ab5a9c8c290d4f5750fd0c48bca9627ea79951fa6296b2c2f08e08fd5f55d0f09a52da2da31c6d9822b462a7238422470857d4b2a62c69e9827ea6a8782864e4548639320a114e38d35136609a68b853cbd95b060895152698ae99a2cd4b45cf30f344c758b689c8c71fa9a95d1632d6a782c233866b2671a968782fc618bb19aa5879a9e296a19fe1823349c96d4fc5d4cf48c6140cf46d3f574be8678951b634d4b0a598aac86096b4f49a843cd893d46d7513d0c51d64f4b6a7e091aba564d316636d173cc26a5b5170f30da7fa8617b19e9e9314bcf1)
(br 120
(k 8 16 0x21628e5b4f30c750c778eb0a585f4558ba1ac0baa59462fc5f57557446c9fada67811a1f4396744a99508a2be2be43c6d8ef4fc65caf8ef0ef5ed47574ba8de95b0b357499877833c6dabe58caeb5a9f8778f750d6d3340668dace87f866abea187d57d52c4a9855a443d75294266618bf12a2be4d4ae94329630c50c7794b1ee3056932a142304a315d0f2669b62ba254c51d64ea4a1250ea6555d06d9de5d49504bc9f8ef28e2ec5189a875304669b6928eb2753d)
(br 96
(k 9 19 0x5742d26391714b046a968ba1a6282baa598a2464dd0d02ba4693e7b9472b4d2a6a18a0ba8d31d4c28a528462a2e22e858c2a5e24a294be827a9a8ea12e65d250a798e25ca52840a331ca9a9e52c8b98a87852861cc528e495690a54f4bf0a994214f13e54c979427e9b1055843535284a50ea3350f087a4a4d4b315d21a04fa9654cc4a1a50ca55a41fa43cb499a4d42e89b34cf71350b30ea879fe18a434b383dc4d4ff19e508b307e935284bf52c10d31c679173149a9a67988682d2fa2fc152be8a10f712e8693d2942d25f429e868a9294f717e7e84fca58bf2ba3f547314fb36c3f4868a51fe18a878c70ae9351d42d26d90f314d30b889908f25e714a911a0bea725a4ae9422349fa1a628928c514636c6394a24a9e99e758b88ad04184d1fa54a7a0a92849e8ad14a5c57508b09e98e4dc568da2a5850c319a14e25c4694a0ea334369b616919a2346d2cc2b5850fd2e21d42dc7b8618cf4f48d2a52514b31a6e4be9390a5afa334a18678c31b645d3d694e28186bea9650c9f852ccd0f75f56914b235250b4827a52cdb14e879fa2a4a56144e57543411a1b57d09c94b27abe8a107fa9646a1a06d90b43c468f726eb19712fa15f18651c5b8f3285753f4272be8509863cc468f703f98629c7b95214b21e5088d2ccad4d4e3)
(br 98
(k 9 21 0x33c758da384d287d8c707999e4c4d309c9422a45885096e1b4eb161286494e14343e8a589b9c24e815267a4a32a7095a34a43c6384c4f334c1b4d28a59e62dceb056ac270b0a16928c69852ca7a7215252c6d8879a69289d3ac19eac96128e4e4ef046939494e15f41691526781ec5b97e2c45645a49f8ff39a4a9ad284548549a643cef0ef2be2ac879b692812a1b561494e12fa6685183ed0d08699e45c989a6798b8856cbea7252c6ccaf8b754d0d0fa75aea2d243421e3ec6d09fa4a50d0d30a708d30b094f3ecf30af94f21e9f9693bd6d0235371891d6564a7ad24c43fc8b88d2d25dd4b3cc0eb6b46b4ad8f22e836d0f1a63ac750ad8cd176708b319e1de698a58e11a64dceb23433c3846d91b1a6a38678eb1a6a790f036ccf166708d302499e51ceb52d7d06794f1b67997d1593bc5dc4e9d6b4a4aae8a98284f34c43ecb31c23ac12a2344c8b11e6759a69a843cc316e14e5a44f831c9c942294b485898910e98a1e0a398e2ec8794b5a4bf36c7d85a452cbf1f66d9e60639475a4519e643c186509de0ef21610e8794736c51ca59e6989a6031cb114e28cdb1e64dcd33acfd)
(k 9 22 0x7984dd690ca6b44e5950879370bf4fd954345a411a2854721e4345853f6555d0fd16934a5f82fca10f263a7a4a8ce80c2ac650854b4abc85e4ce942aea461a6759fa0699522552316656a6a26e2cc574bf0c326e3fc9a8db1662fc951621f414b27a087154a10ca234a91de2ba8699e1de5887f9662dc7b87788d12a5f85f86d21a43c2a49c90d33c33d5b34c1425f55d041b7a15cad9522ccbb2b414b0a1062184951165f8b71862ed231520ae92a22cbf1762a55b0b73acfd49421e1a6798b713f3846db2a044ac23f5d521a0fd7d44490d0db18687b2a9e823ca99fa4fc9e8a157416748cf71232fc59c972b62b6a385693711a2dc5494733c11a04fc44b5a4689f8d321eca92a37a54b4a32ac8ac20b31863362e9526b486ada0f253c14e284598f2e6aba0fd3dc618cf0bb1e642c66cb59ee9b9954f4e10b10448ad11a5989f1b409628cb11c50ca449952d2868a19370469955849e9c23564f4a195f3fc1c28788b30c9506539a2b430c59961234735952a4e313d29e2b24cc7b8cf15d2d22eeb0a7e9b89f88d93327e1ac4697eaf85b89f9c216927a4cd5930d0f0c313933ca39a6778156b493d3dc678384b117630c1b4679521862a4951de21659a1e16919e87abe1ee43cad8cd99e699b6928235372d243c4e4569691fa8695d1d40fe2a4a190b4948d97d0478a32a44a90d15a50d3d147117029e4f50d5a4a143cdb3f42722b4b493d3fc1427e94336c679ee07b8cf4952317e4dc858a793728e7e8db10d26e9e9e615929e50c30c5f90f25426e50ca7ad2b88a94943825494317e9e9de528254a117e56c678519b127a31c878fd35a0d34e4a58a319e4f50d2e271828d431fa15b3f45990b43c38d5f0cf34cdb5d4cd)
)
)
)
)
)
)
(br 154
(br 112
(k 6 14 0x18ee28cdb72bc9fa4940cea2e3dd792fa7e8f352c2b5390a5a2e3fc7ba86059c5894b43c9b8d09eebc9faa9a460f351cb182ba799336754b2860da634ae90d49452d392a6598c5)
(br 98
(k 8 18 0x2ba42cc489d2ea6f8f10baa967985742b54b14b4dcf30235372965ecf321e17543c4e8ef17e5b9be608519891172263bc87856478aba67cba854c8b90d2febaa1e6f98218234c1e97514410f1e68984f97e29c51982369da0c9ada54cc106b49d37a5d48695d304a9a961dafa8ae9ab14b21ebf843d7f4c45fca193954d5f0ef14614b5d4b59954c57d1f66d86f4ba8b5abe5647d53717521a2b54b3042627689d3c5850574ba9be3bd4b15357cbd8368a59b62ec296798b75ec5198228e3cc5fa6615d0f1674c4975286a59da3d821e50ced3049caee1753c2272be9bd06d234df0614ceab2368c1434a5)
(k 9 23 0x9c8a185e54f1755bc9e8bf52c52cbfabe38c1561a130a9e97936d5308715f3c26e422e25c7d5e4db52ca7a1e4dcfd02e93d43c9ba162ce57ca790b4947f827a53c0a513ebcb7231253c9b52cae9fa14a8697d1670bc9367e93a03a8c250c5d43aaa6274fd0fd2952336cf715d21a13e53c21adc9ee0bf59ca795938c7fa964dcf30c3029e54caeaf27e95952c6b50f14a6d8c73bc27a3688d31a1532c69e96d2ea868a589ea1a4e9be10f1ee9298501224a54d750ba2da869a61fa51c1fa64cdf1761fe3bccb96319f1a54f4ac89eaba5d4df3040bf27a64c51a2e50c7189f0a7af2564ef1592ba6f98210e619b6a58598f32be2d650cac9752a615d35a695792b20eabaa96609a60fd614598d3057cdb52ca994f1af3bc6984f4ceade57cac963036b0a6749e9535d4df3042da564a9982b5a1e0cb9827e8608b33cca18e30a79535e4718ba86533a2eab5982878799fe919da0ab1fa4f50f26e1be2b2598a514b27c518c73fc2a635a52caca728794713710e11e2be358870da8790b37c7f8a309ea1e7e9860f7564a78bc93d574c28e30df2baa59233cc52caf85f8f737cef06b0ef0bf27c468c33cc30d0b1c66981fa5489716e43459a1e3cc296608bb89734cef14b2be43cff04e97531a14b27d0f10f3bcc105ba1e3cc7f9472cc52d3137ced2b4588c297724630414b3051717630c87860a863fc614c98b195d14356443d3d09ea1e09eb5e878faba9826f85b4c12621762ea60a2e0ca2a4ca97e699da294f1)
)
)
(br 146
(br 112
(k 8 17 0xb699a19a62850cbe8ad6b421e48c69a9e3725f55b2862be34c9188d1faa3ada3689c829e34dad28eb68da2281d42e848d08b8a0da14756c2cd4327e46bea669bd0753f56d2fa54827e4e56d2b5850cd1be24634cbea9e27ead8c3286868951772be3ec33c79bea12333462a8e21a334af8b309fb56fa8f228ead87d47912351d4f07b8cf48c3347ea8e15f714d68b31e54b10f1fa2dd370fd10b1de3ec5d98a26e3cafa1620f4548a399abcaba30a634ae85f8c31523683f93e15d3acad84fa6e7e83acbf254574a58db3353d)
(br 120
(k 7 14 0xfa9bd334be9068a52865f5b913a0db3345892a6140c33bc698f33344a8a90f327e628146628bb1522cccf0a399a2a4c31644caba1ad2fa62aea061b82369851820b4a7e50cdf1820a3574b7858a7e6798a27e50c2e9c5067b222661b633d3f0ef50d5f2c6d686d8b582ccf71dea38b2ae99ab682f6549823353d)
(br 102
(k 9 19 0x5649c84487304aab26188d09f48c57457486ad2634cf4dc48c23c5499ea386346d2f62961934dcad87d5c121a695692f650c59ab215d6b49b8b3152a38ac98f31a14b5a46e47ea6e4e50d294f3070cc998327d5908695930ca50d3186598a943c27cae8a942c2ccad8a327a53c314a7886ab257ca3a6e7f9be08a27c5a50d0b225454867cbd9435644fc67a8e294df0a93fcf707eabe1ad5b48d9632ea5a442c99ab2574978e08a92ba9e8aea7e878af9912f26e4d284aad20c52867990f1ee3f5ad0b496711b57d9d2ea52a960ae8c25a4f715d33c858a393927e53cf348cdb015f0e6645591fe9b9875a59d2da0608cf2be12d594dc6d88784b4fca38ac93f28ee6aba27e0b49514b2ba5487f8608d28a5b3e6789556419e0a9f557453cafadad6830445ab251c34c7b8bb146296a399e2ba50c67a1628e7982b2d6a6e2a44a9fe468b4b2a065cbb98633c85a6eac93f31a50ca797900f6618db675692545a595294ef)
(k 9 20 0x1ad3fc2dc2866d86d96e2d252cc32166f93a0c30e62fc6d8da434a516927a1b4ae9fa0be9392ba548ae88a434529ad36cf715d2d213728e618b70aeafa2fa3a9b64e85b91a2b2529de21e05f982294df27e2d2304a39330afada51c5a55d4fcfb0a518221c9fa1e6d829cbea9e2a47d94326e5750b14328e3042d2a195913f51c09f1b5694dc5490f37cff0a59462a45b4ae90d0e288d52c19d1b4c311a9bab62ba13e2dd692f69f9be11a3f4ca8792ea529e61b615f06e37c4396916e6d9820ca93a10f1d4b4aba6d8ff4fcbb836d5912a529de62828e2dcc317e21c9d0da1f44f8a507b8ae95914aa3a961ee53c5fa4643cdb021aac9692ba9b811d4b2de22c54a8e6183694a3fc5b865cb48ae9694fc978aea8ea590f36cc53ac11a3690d21613728e7990f0872b629c3ca1e537152798a396936c879d642c2da574439b66098a698b69ad2ba1c12d227e1e628d475b49c8da09b3a21a6b68a794b6b4be8da6948d06d0ef1d637c1b4db53c3ada703123684537c51ceb22c5d0a59a61fc6093eae8af93707fcae9d637c34ca34dc7fab24bc1594dceb1fea793f4341748695d15d5f45d5f532a5498a1943e81166f8da5d41e831ae09d51b4869825299e04f98228c0d6979662ec5483fd5b0aead2434878a90da6098614a7e8368c51525750b16e6f84dc9f8a51b43d9e63dc0da3049e95d2a41746993e2cc26e51cd3106060afa368ae952519de21a5d4f710d1de28c549e66795a17d0be8a394f5b419eac885afa4fd5d16d27ed6916186779be3681e63f54b1f6a384194e114db0a381a97e43c11c1a94f14713e53c3cd4b1de4588333c6d34c34d0d0f3254b1)
)
)
)
(br 82
(k 8 19 0x9787f53ca582e9be3ac52cdd182b4860854db9018f52de56e4c11be374fd33ac287e8ad19a19aceb2a015ab49e6ce91718636c7598a6346e837cc51c55906f9c13c2628c69ba9ca1a12f0fd0e2624b5b4a3c26953932a1393146eab286afa3b421e38c6d9430c797d272a596b0db1faad834263c6da964dca196b0c358cfd335a51da8683f45ba1a54c36df52b210f2a6c69bd1b326e7e8ad374768b16153d037c4b86d52c4a9da3349c836cc14f575)
(br 98
(k 9 24 0xa918642c59061889861ad64f90b37c164b76743aa734a396b1c444cb712ac480ae09c8b18e1e4df07a4c842cdf30457c8b9772de2cece86ccc4a1e3cc1b657c8795b1a633e6e9171e69c98953c9886e9a538a4c54306f9f643c57c6e9a538479a7e54d6d32a0df4bc79943097b0a5dcb59a10db5f59d0f3654234f29ad0369bebe9a515315b4fd956256909d0b78c29c167d690dd30a9f85a4f325e3754b286ce8d0836d4b26e16e6eb0a57d390b48921c41b4de99d4e57d0669bd1671c513a1143a8c36146d37c3d95aac8798b585d1e604f88d3ccdf1ba9f85fdc552d9d05f409f2be34c5d7155933ca988d16e30cdf1c25689fb123055d18512f52ca99431cd0a586cd532968795f735c534a1f66759519d5f5390ac8f37355d0afab650d6d03fd0c9465fd4b4c57543456c9b8b38e298f05d1ab6b52f2d6a79372b615f29c35a53cdb59c9b8c338aa5b0a0a59ad36c6d19543485afa182382154608608dd5fdc51c554cca9850db0aa4a81ba2b66fa8e6190b16e2caba06d06d6e45d14b26e53ce299d6b46b47345a4758c1704e884d937785c530aae9955e422e13ea390f73425e5fd4b1a62dc8d8d292f3cc87a62ba836cfb10b16e22ead8f314f375330dd4c422e6e83ec69962189236305f56b46e9d51315d46d1d50b25d55d0ba9312b66d8ef1e654a8e0a39b67d8df0b22a422e6d90b1be6e83745921ab4a86b68759a5056c5194336c798ba1d56d0fb14f3ad7d4e4fd0615330cf30e57d472864fc3d8d283d374a935a34a3041e9754347240ba608dd714ca852cc1674c289506f8f3051a362645dcf352c2f6368dd32a745476745f4ad1472faba8f21d1674e08e8b8a3a2f2af2ae81d66e97d1d532a5f4fd1e2ae9894c4374758a328e0d33ac2fc7354b2fa3683ac99a96c295d5d452ca18a5aea2b50d564ed)
(k 8 18 0x1824fca59be46c564388bd8e116e305394f41a609d564b74e50d3744c4c894b25e76816f1faa193727eca83f4ceb2a708654fd335690d34e42c60e32a4a5ab65a4fd1a51c2768b11e215b05ed5923652dad4e5a50c72641636b5a53f456c7e8b72d2655d537452cbd817b7555b2d65a5a521a7e8ac8db4e4cd4f4e2866898836c699ba4c9faae82dc54a7267416e31c8b9374f418645dad4e4ae82724f4c71692fc5d09b8dd2b69e9692baca9c20c726e9e95d2c4fd1e20d3bea6e4fd0fd384788dd2ba264bc9312b276b0a4a8dc97d0575c536c3dc878a590f4c49e8879a626e5e55d1d4fd14b1911434f4ac8a1ada8689e9fa27a3f4beaba27a21e574d69233f495334434b11e215d1972ba7887989e9d6609be1c68b8b69fe48c6150f0ae95248c8796621e48cad16e1463f437c5b8c29cd3051721e69822e6d8cd1e243d3d143564953b575)
)
)
)
)
)
(br 45
(br 80
(br 154
(br 112
(k 8 15 0xc90b79632be5752522e15a9c99e19291858c8798e314698574a5b3a2b41fc634a537a14637cc516a928a58ad37a9c99e2fa12533c6b0a5a4a16a31d3967c13734ca59661b44595a0db2967e96b575230acbea4e5852c41922c46996661434c5fc51a9e50c3d94b48cafb361593ec9e96f2be0ad56424a3f4d3176ae9662de1be628b51da0df1fc548b52b49c99e4f8a595f16e4f4b796b028ccf43c918be90d3fc27c518b52667b8679de27a574c710f14a2ecc549453cb187b8fb52c31c698f7342ae94727a7e86387b90f29e7e98d33e29e43c5495a3bcbea72bb8678b31521b4376654d0af20d318e7b8c3a1e37dcb10f1a6569470878df26ec996b27aae9fa16679891a860a595f33cad18a16a7e9bd4e553)
(br 111
(k 9 22 0x5e43fb6667c608ed06f1663b42dcc1146c393754c61c78abe28e56487887aa610f02356d2b2608da25c434be90f5d4c50fa0ba99e26e79875304ad18933a768fd0ac9e650ca994a2a650cb368427a0f318a2348b9822c5371e2ac9432bed78be9752d62fc649872861a644ca9abe43ca7a620cf96b43d532be2cd855bc6241da31559674e29851592b4868bd8971dede850cc49da435a505690d1e2ce8aa5f41da36c4c98914a494568be8aa3c5674f41da2accf21a4c4ac832e76af2494d1a1e2ce54c55b86ba85f8295852be649faa58684219e65f43a90b0af98213254cafa6264821c29b3a192194228511623f852caf8f15fcb59754c418e56433cf121654c5d17d0ea42cad304c500493cc85b424f8a91161c4af9822fa10ece87f17214b33c5f4789e61c42e443916608ef3148d16614f2f659c6749eb125d54b30e19e61ccd94f2a65ad0f1532d6af9da3f55d0b69752a6868af9e121a33a5acafafa5b45f57516d3eac298a0a90a51b4cf30e1a144c7b8e32fa34c8595f3045b95a3f539)
(k 9 24 0x29e51c15a2545aab251ca9a6e2b29193102ce51cff3144b8c910d45d4b2460a30f651cc53ec2ba608ba93d09a5745996b30a31265c5e55327a53cc143c16752cb195d2be42cc145c2be54c4f982a389195f15f6145e54f28e589fa6d848c3185753d2864f98254c2966084f40919a13faa9af2dc96b1f452c9509e8ea4f9827e858c0fa21cc152ca797d3f47d93a16330a7e80f3382a987b52cfd2fa2a63b6baa466094a0ea2942ba7e90d27d2536c30a7e9622d4f713111a324568b111204b8da274c50fa15f057c751842593e2de53caf98532ea99822c4fd36cef18904f937262234f3162628a516a7881822fcaf9fa15d2b25d49e982698b5123296a182fcc114636ca598a8b830462a2e34c919e626236cb716b04cc7b32650cc114654c5ca962865acd33bc134c296b1722461592dab599d3125d49e982698a58b915a778c543c43c30443a4650c89947043ab2778f33247f9da0ac96727a858db1ee43cf115f21e768568ed3bc3c45acd098953cbe93d08d51ca988999f0ed14a2b4bc851aeab394f2b2a5826cd3053d4b67c9b84dc78b266397b136628bd8ef29e48ced574f314f10f28e2961fc6096a1d521c8d147294f1079a8e53c608f121a6d8ad0c53bd250c50c53bc5283150d2da6d8b54e4cf07689b8b51eea98778ff1ee2cc5c8c92354b16717e5647d88b8f73c5330c931c1de3fd5f15a2da4347fac63ec918798db0ed3fc77a96a18574ba93314f54cc117930a0cc57ca38f66d829e6250f58d0b16217752c15352ca795f3046d8a732e878afa8e769fa10d2fa5b4858678ab0ea3bc7b95a608b14e4e3)
)
)
(br 146
(br 112
(k 9 23 0x34a4fcc696b0114ad236d6ac633a694c2ab606519d32a1372ee468896b42cdc137a2c99a21e0cd07a46b3a6f4a516a33a2e823659863a460998c7246ce9e643ca53342e92a02cc639a166445334de8fa26e51c1be1ec4b19e528bf88a13931c5d0598ef33437c7598a34c8d048cc717f12a67c77a6e66b5a26e48c878ef0f63e8da6140598df1a648c67b5a9b99728e3695a0878878ff58de11d635acf9b94dcbd94f0f09634dcbba9686ab20c516a3ad4f3ca6743723147d9c913718e0b12eedea8e715c133a3825dca3bfa0ad33e9b8c76b46d0cf8ad4dca7a1aacafa0db17e32e58c36d2357d3f036d5f4fd33075a1e16316236d3f57d391ee2c657d4302becf98e19acba7260c97831d0f32e2d53f56c1be34c6d8cf1deaf9230df8da7da8eb68af8bb95f6b45dc37cb1abefa8f2afa16619e3ac5ddf54dc34c638a716e19a67a46246af83f58b5f54718356c56caf9230afab2382d68f70bb95f704e2bea2b2be8bea113367d448d5f794c2a6ea7828e3684d3343344f8b12545684344a962624bb8ba2b65dc9190f1d622843c2fe2b9ee3bc48cf333421e3ec6f99e2ec7598a468750bf1521d66285fa1a3f57d52c2ee7145887b1d6114c50fa2f256843c6f8c72be628ea02eee6b4251cc552c588f7234faa7eae85bc8d8db34aac95d0eb0d6ab2b796b2f64fc3dc7d8ff58ca381d4b1beaae8e98ff35e33cb593f2f651caeb421472ba7547599ec5a6e15d5ac7594330e5b43ad6f2c656cd3070463a6e369470ad28e54afa0be9e637cbf19e4fc1e55d2de156b18db52d3d)
(k 9 19 0x5f49793d3425d4a53ccaf98e0b71be4690b34c08a2348704393f27c4b84387917e3fca504d9e65b44fd5d15d6b4b11692ba5b851c31d370a952cf30ff21e14ca333c50cb4a166f82a40a921ca58531747b08b234cf18e758878779c552c1f6af9a52d20da6b41723ec9f19f1edcd2d2ae8c493a9f8062ae8519522e823cb91b48699e15929e52d0d1762d251cfd2942fea59d66d851cf3079a6e43c3cc8da9e1463cd4705d0e21b4db1de678eb34cc50c51320a5296a188319e2ccdf12f0990fa294cf3ac21a59c9e91a42cd3036828e59c9f31e53cf71de2964f50f25e2ba859fa29642c9d1d40baa866353d03127a51cfd18a4a89e8ac95f27285887a5e2bea38da06d5f4450674955a50d294db3042942664e4b498a3acd32d45745f8a911a13e15d1b4b1314608c294a0e2ada548b107584daf22c55d021d471756d3141b49902e85921c8d17d2f2614a533c29e639471ee2fc28e679691823aca198a254d309e9822cc5f85d14a6d9e214328e2552305695d11a9b8ae8a951ccf04fa6e5f82346993705687b11aac92f33c31ead8cf2ac5d056c5991a7991b2bea380b313ece97552c51c5a4c52ea9b9e6528b689b94327aac88794b2be2cdad0a59e660cafaba0a599ec995b51c1594dcc39e65296216d2b29c82956925e5753d286858418b314653c2d2c19594dcaf94328e7f9be17e07ba8e5ad5d2be5b40b6b32574932353d33c07f51d6d18a7f8a53c4574869ad0df11e229951390b699ed689194b1e2ae8aead26545d07b8f150c998999592d6ce99519951c3157515f28642c7ea722969e94a6d818aa794b28e678f317719e2969781fd5915952c22547574b13bccd)
)
(br 158
(br 186
(k 7 15 0x32a3cc608cc8798db2963a8b932a2c41be2c4bb86f89b43c75324fd0194988c137c718453246795a3c421e228ca94b3242a8cfafa144cd10f2fa1be43cc916e15d0e23f50f36c182879a625e43cf10ff21e34c7892a76830466a6e3c47d94319951c0ff3b4cd19ea596a15326e1da87889046c8799238c768db54c36c7692f58cb586f96b56d853f43b42c96e25e6945a8cd50ca5)
(k 9 22 0x3f4e119221e734d08db3341c67e9da3747886e8b597f3f473422b3a346c483fcdd2d23cc18e9b8ff39a3b4878d3192418375396843f47993218278ab60c13347ea860fd3b4879171fe2860e1234fd0bb91ace9895a54b0769fa1fe4345ca7235a234bb982b18608f6836c7fb5a9c96b374674ed565a513912f078aee3fccdb3a7b49cab650c26ecea8e1824e5590451473743890d236b48979430e14e44c8b19fa375957542a43cc2723f49f152698c11d44e479875114e68374a5b123f4ed0fd12a114990c13c461c9b82c67d95b734fd05d162224e6a720fd3747684526478b2a5a837da50ad3346499d1da34a43c0fd272ad959694dd0cf2d431636cfd33a668b22861fabb83045567438c668e116a3f55b12f2d64e5630cd2726247e8b51f632410f312a99595bcb1b9a19ad087090f36d9543417222e36cad9ba7e81b6879373f47999a0e11723046d98d3f42866d8dd1c26684c9da0708db3f4ce93952cb58334719faada1ad2843cad99d3f49c833460ab25a47e84cab6d2bea0a1939564a595b694163374d29b61bc769facc92a1b4a50dd15346c16e4bc529825ac0304c7574b4ad63a859c8789554d1b0df1a62cc4a88a0ea2a8a5374868a58b69e21e24c56b0ed1c29796af685a8a50c914a30446c708a537478843c753b4384718dd1323b47896af695a0ad94b67c569c20608aa2653732252c2f6ac9770b79c2a9b5a2ce5acbb8568b196f385532b6fa84dde316e3fddd0569c209521ea996e529ba4353916721e3c6b78c3ab60951b687ac65a41d6979170294db1da34d0f22ea9a362de11b6844a99356c970e11da374ad2620bf9ee1ba325670c95bd5308b94a588ed09b91728cedb5a66c3746497f5dd4b1951daae82dc7698f78c9798b10d2b49896a7e8ae88794b1c2768b49591da52ca567585)
)
(br 118
(k 9 19 0x97897a7e37a10f174fd33a0afa8e43c5d27ee281107304a388a991b1e4c52a4d689783cdd5314cea1a2d646c7e92f143675a5086a1e1ad6847892350c978af878ab66b4de867a46a3aea12f54c53d330c8a1e45d750bf25e9fb0ab68614ca9436740ef5e4be9432be6287d2ee0cf27cbbb3a08d94352caf90f74c34cb5254296ad83bd4b2be36852c9793356d9d2a6cc81de38d770ef65c9795f52d8503acc552d0d5d55919313229628c1ec3c49f9d65ec4f982265c517d1e23aaa587554727e6f83c4c11baf289f8f15b5890af85dcaf94733c6f8db386a586d85199e37c75a7e8db3a2ee153312a394f17b33e8b833c9f8eb675772cea587799f1d6c382628b8b753cc39772ce51cc4afa7984f866aee2fa46d310bca96324af8b951c51d533f423644d471de43caf93f5ac54caf852ca799f54dc50f32be13f21e3bc5baee57c9567416743d3f5ac7eb0a10f2469f8fd0898fd2ce674c551d9506f91b3144a95f30e48c2b428e61d5313e6289504f98ace8fd0a92bec2a960c5794919bd4127257d5d55d)
(br 134
(k 9 24 0x3c666cbb99d0629cd2be5ad4f7143cea79970f2675a532a0a79fa6746e589294d684c4e085d624a583f4979c16745a96b312d2afa0f23ba25e54e1535a6080aae594a14a2a64bcdb4c42d5ad3f457cd6b3ac283cc30e37cfd3667ba865ac6791721e58c979331914dc262cb93318a36648d672c64dd8918925e4cd5b15b4fc4bd9d655690e10c919ae69a10d31c61c252b0a2d453c5ac6f92f4fc2bebf85aa5ea58caa86e282959531a7344a8cd87594b1b634c7db0a5f4c502ac62b9667d852fa6ea7214b1774e5d5169286286978d699b25e9f939654c689f85a4f32bea5852c878c73852f0e6aee9cb0a16916266c9793965495675590e119218750c57cada724fc21e7e93133a37c53c7f93322e312b1a8608d304559632be21eada722864e47990f1ad5a53f7541629c93f35ac298a11a154d6b4a1a638c7f8628e32c4b55b422e4fdc50a593f2e4c1079a7e36ca9b120f37159d19b1cd1baa98c131257d7f13f2a65f460ad617d1ba3ac6da96296675373f4262a981be324c51c279a7eca8608fd1375ac27e374c93aae286e8fd65439a57cb59931bae28eac2aba14321e628918ea4bc61dc52b60e6b120625492a154568b10f31d609b99e2dcdf0db3b64dceb1373cc5d05891e4dcd288a65437d7d3143cc9b9171d53908b8979beaf81fabeb5a5dc0f66f92f57c2864bcbe9b6b1a961d638cbbab69883147e88797f11757dc52faa593757452c2a66f8ff1854dca198a26e5a84dc6f8db314cd56575)
(k 9 21 0xe10db1d451c51d892eebe859c668b246a361bebf81d54721e2b29f9372fab58117304b38db1d56b17727e8db0a18536c6489f86390f1144698546c9513701648d6744c9893159519534a2b47782e825ca516254cdb16a3cc2ece11be1ee336c995f18f4bcd68978e31bea98c79531e63ec5f8e11c68da962b47799526eb486386b434d530924a8a798a6d8698a50b3a9e629e60df15325ecb8f736d4b4c469429e52c6490b1b662dc133a3682d657dc514a6a4d2a9e6b539262be8708709170ea5496906d8ea0eaea85a46e8c92cea393907514f2c643caf8e399b22e51d53172eab5a368d68a795343c56c98abe3ec19d4cd47272beb321696b5e502fc6e90f22e37dd5174324758ea3cca9314374758d69c22a414636dad19a62b4a12f272e286ecbf8b54cc989396b5855b4614648ef1ee45c1ad1d6d0abe61c36c79a4656d470eb4bc54c3a63ada157c3ad2350c12a6b4c2a9616b57cb19850a31f66154b36d315d451c4dcb48b5a626f89896936c1b6755472964dceb087851a964dd933127041a6a386e8db1d626d4b26ee28ea28e1923aa45d370f322e36d4b0c926e1bea5bca29e98b2611752cb38a39b66a5892d6be8ee9c509b6b41be57c8789f3143286d89f12332475182e683abea0df51c1bee992356caf8f2acebe83dd231be3bc1b6304d197f1e6e6a96a986f8db136988bea6eba80b25a59d51c98b2a0db1c210f22ea99771d662a962be5dcc9a9e4dc5fc6db2a0b585574fd)
)
)
)
)
)
(br 110
(k 9 18 0x236b8850c5516a29e50d9b2a443d5316127ec286944c98b2ce4a84fd872fa3ecb49ca0896b44c9892a607f932385dd0b52f6384b6b5a1b62cc756145ec7d8312da9524c8ad2941832ee9f8c2ad6ac8acac62c65dd4b2b6d2815cff1b61ec8b953395390ad1a61675846987288795234c51cb7624571890c7384b68b71ec1fe4a91a0c943c43c7d99e45d5346c13e5a4a5a2e05ba1663a7e3ec1b53aa4aad252c5ad3f3dc1e2638b316a2dcc48993fd4310b10f046b4a648d28a936c950ed16e27cb53053d0ff12e2ce5dd3f10f54cc4831c548ab16a38cff0a7ad22d49f8ff3dc095384314c92a6625691672da9196ea185f8468c533c65c2fcff3b4314db0b513a254254a92dd390b09fe2344e84496a254c143428e59c53d532ee4c8a38de98a13f146629c530a7096d2f607919259cc189931443cc197d2a653ca397b394c296eb08395470b39ad31472859c59c8d1c4b6a7e177314cba968db3a0c52d24a89f813a708e226433c654be8e222ca93151b027ea797b3144f4b317d2dc91932234e562443c8595327a17e61cb390f0db4fc43d5346d6b07085fa364a846ccf394ad0752b20992d2234ff1d616e7d82dd472a652c53d3f17e8d98a27e2fc3ecc55acc157461c22eb48b751c2549e9855743dc7d8db52c15336c28e60ca99b67592316e324c71f642c0f642cdb45c08a18e52b0a2d4f753c3ac3346d8b70a5324f704b9b62dc7ba2ec78166528d315a2d4e114f2966491b14738c28e3d89f36c8597e09993116b3dd4f2ba45c9e87ba962a6c788596365cdb09511a1ca254991525b815c369332964e495086ac217633463ad2529c2099871152b097127a31ca50db0db52c5f9ad314c943cfd)
(br 112
(br 141
(k 7 15 0xc18fb3262342c46997711a3ed472a621e33c598bf1f6a5861cc5afa0c530ea793f2962fa6f4c4a8e2b65e47daeeb08a390f10f28e34cc70678e518e878fb5dd5914711a5f42ee87a96aea4a11a17732e6146d8e343d4b1a67686d8ff043917584ae9632fc648312674b115a5fad215a2fc649f62d233c638cd22e69a7a0a918e335251dab6816227cbf16ea3836c6397e57c468d345c17ea596d43cfd)
(br 126
(k 7 14 0xd302d441a96684999e65f85a4bf0918bf3cc60ceb1b6a78c18624b51a6718bf1b642d5f31c0f360c9e98e1f65f933296a385f813e529351922c45a97e26cf30b497e6d8b492326a334648b534d170c2ad219a2b464aba1b63244f4a59352664dd5316951d8f1632ba2d2a397e0d319236ceb1852bab4857589266bba9e7b830aa9ad268461492aba14a9a8bb9532f25b53317d2466b5391532724cd5b19314605595f494cd38c45cdb52d0f)
(k 9 20 0x4343dd3f26e51c2542cc679062d2c5a7a2c22ee15a9fab222e2fcb0a961614fcad8eb1a613f30a734ad8731b4254832d4434cd0a3ac2624c2a969e84fd3d28eb684f49f8bb93f13f31c7598a2d2c2a1aae819a21c5a97ea59233b4f319d2ba5b4b5a6a15a2c64fce50585231f69f91765409f1de648d35a43fd4b4f43b491ada14a2cc3dd234d5430569850acb1a0a95e4ed15a5a8a58a90fa5645286393ad296d14f2d6bea6a3345dccb9171ee095654ea8418e09851b45ad8b2d5370cf34c33c5f8e53ed3d4e417e184434a5152be8568a919431cb513721e3fca395f087ab251ca794b48c51ca596627a16ab68c54fc27252c999e618e7f84dd5943d5b052d5b5f49faba5885d8a30a52fa2cc5696a06d15f2943e8952c4434a913d2d4c70c693d1e63dca50394b115a2d44aab2584aeb5a2664f42fb2a6685186547d8a31e4950a32b45a8af94b21e3bc7d8b52c4c519ebb810d2fd330bf31c678d31ee3bd370ce939564fb2be15a19e56d3903c90d70456cc553d0f1610755b43ed3d4fc0e6334f31b619a7b90f19e1e651d5b2bea585687912aae93e19e48c87833d0f1d63ec9196e2461f652c1ccbf246bb94e1392ba67c9fa462fc2724fc1e94a39466a1e6381951124aab266819d5dd592be53c6d15256d7d14b4340da668518bf5f561056ab29a8668bf13f3ed3d1592be0a30da568a95f55d4dc17e3ed3d2da33c2d4ad1a1246668beaba7b8f60f723c5382464a9ee598ef0548e51d6a5856a7a28c43ccd1ee67852c5198b4dc7b95f19a5d843c7597629ca38f31de1d652c6699e6284dc91a1e51c7d8f31d62ba22c678eb3dcd32344cc2fa27d3728653cc293d2940ad18a8795f1a69c8684c71fe9eab60668e55653929e50d2342d25)
)
)
(br 114
(k 9 24 0x3d8a195327e8582865989b1467fa4621648d1704fcae93228cff22e4bcf123609b16eae96125e42c5844d85c8a71625750b4f4ac93126a2c2a795343c8998e0ed43c494439592d25b8b10b11fa4bc1367f8fd48cc73ac216628768b118a45d0f3bc2ec2cc5b9431327f9f61232168b8a98fd1391fa919da0a9a7a53cfd23645d0f1e271818a2e44e8a546c46c8f1464e45b92f3fc8985b9f638cbf08d93945c5f8628b712318a1467898e24643ce317e7f89c8979251c6878f142c46c4c50f1da2fcef3344f49c8a1ad24349189c96e15d46c29c878bf2dd310668c72243bc5fab648c7589a8b743ced0ba9252b21122ac47a7a15a5ba1e45d0b34c28e4bcff22e07b0b1172b48a92faae93d13515225c4fc7598a29666a4a2cc978628a51667ea1e135294494cd1662ecf119328627e5743987f2e42e4978fd43cfb11b1531d68794705529c14f46d312168b9a627e18d2c42c4c51a64f51b04785f2c42c45c9351ed250878a7a2e2faa38a38be589fa23644c4e49e85f28e7e8b94bcbf36c2d4668538b511a54899167023c519532ac56a6a1fe45c4da7aa584348d2ce57cd317e22e54d234e41a69c9590f63c45a4be8f117e43c2fd3f0cba1ea5aba14b1a6568cd14a54d3d46c0a918a878f12643c4628bf16a1464c8f6056946174548cd2243891a9282dc29ca929657ca9a1e1772a6878bf44c758ef4bccf)
(br 118
(k 9 18 0x9518aa597e8b85d54b4bc5b8ae84bddf12ea5852c9e93530415931d930afb8e59d534e414652a5e878b399714b3cd2303697513f3150f0ca8d8bd9751533145ad3545ccf0bf14f2ba52c7991b33d1309c96a4bc2bea190f24656ca5aea15252d3d2ba2ea2cc52c478c1314af9350478a34e45b84b9e646c8d13f05194e2e45f88b52c564baa1e3d99e7f82fc0bf2555b12e1521e4c543ccd3bc161246a793d31c628b327e13518a5d4b710e87848c6298e14b2eacb94e21c4e48d92f1e252c2e44fa1ebb89e92f2dccf3ac57c254528fd48cc48f114f2be5a8a7891a7e43c7786526a648b70c914a2d4bf13d29e57c43caf9fa3bccd0c71674fc11b19ebb9892a47793514f3f50f1173c47b08ba7a182868b697d27a52c7e96a0ef22e9e87795d3245b92a1fa3cc67a6a468a584d50f29e1d6af8bc9de9c8b70c38c743caf8639de2dcfd12350d5338c0b914a2a4cd8f617d2e4548778f24f83acc2b22a985ca5e14a2ccfd17d1722cc9a8c52a660a1e0a5304328c52fc2ec27c9784517e608a196d334529e26d86d97d1c648c54ca7848c9b27c53c78846d5311a3f55f29d170304a712a8b96e04fa2ea795b27a38cbf017b5f456a1a9c95d30a4d491a9e4f4cf17733622e2dd532b21d6112265750ca255390bc9750c11d6aca720c153cfd4d461432854d5b1d62b49515d4d53d43c3144c49a89aa7250c56abe08f2a4648ad2f23150f3bcd3)
(br 134
(k 8 18 0x62867cc498f2d6c98f70c55653726a4f4342734f722ea1975137046982a78f74e41694dc98a9e45d330c72ee5ecb393356c314cb8b310e0c293d13a648c14bc628a594f2be5898945c14b3f4519922c443c608b1897b2e63cc92cc5c8609a67b85c86799231c4b826a3151752cbf0b134cf30324a3182b38678ff1662fc9714e1a5304538cf1662e4f73ecdb057d3927a52ca912350ca9857c87952588d301f6a1ad22d47b07fa723345687d1e61e63fc4fcb71a65a9620f34d45d16d27a24652c9a9e622e43c8994b58460c7b8cf4948d3040a7aeea59ee18f2c621d0f2be2be638bf36cfd05b88d1855dccaa7e56cac94f33654ca5857d692961ee9fa860ae94f2dc67a7e28623450d77336b497d1f611a2fd4b3ccc938c2c4ba8f714a52c5641ee5293518a6097513f2ea5652508d2dccf0c5246136162629a652cf30c50f743cdb0bba9e56c6d95f3f4eb)
(br 126
(k 8 18 0xb6b1e12530a645692da24a7b93353c53cc2ac20bf2622627b92353d5d2721376bcc7a7a2d6266a798f50c169254bf56c22c4693506d3148b81252c45c9a62dcf317e668629352d2649de21e69410f29651d692fa5297e03713e289660be9855a42c2a792e34c518a929c30e3525f54f27a51ca52fc294c10750a9294b33243ec304872c61cc051a62878f353cc717e29c1251cc4397ea38a387b3bc3040fa2e628628a7054cc10830fa5898a0be59a1e162304d3192669b607ba9e5c8c50a792f2be2ccc70ae94f2be9a87518a778978213dc31c699351de26c3a8c51663799218a12f29e51cef1666494b36ceb0458b33dc2ccbf0b139e4dc9198e26e7781534f4c113d2a666a1e53d0b0548b116687810ea795343caf94714f2a6638639472fcc136ce3)
(br 154
(k 8 16 0x1f47f82d62c4db19e4f485afa19e42c7891a6086d8d32be5acb194f0fb1e63bd3905483287919e368c953ca38a1aa6b6831c7787d9b6be8529e23247d10b1e618214a26c6d33c6491a1de0d699e34d251253043ac3acf316e305891a9262ba96b5f44c4759251251e6679e21d664aba6283bcaf8fb1722be1e66498a6d93a07889e8eb52d251e62966cd3933c3c4a18c92960ae798be94b4e4e3075ac608d3cc75a7226e9e9a65a82350f0be9a648c2cd4b3cc3cc4f99e29607b3dc679e643cc918a3bcad)
(k 9 17 0x14328e3246d30a1cc2b9392ea0b72d22545486d584ba80cf234bac0a294c28da34a1743dc5b91a4a98271812a5bac21665d4f303699233c5b9823fceb07b94750cba98f17e2ea4bc5499e3acf10db08792f2eafa8598891e2ca82cc988922b460bba1541c616e608ee98b585a50d31e2ca91a28626ca5254e08568f108d9472c652d7d12aba850c469c6528da0cf1fe9c88ba3651ca594311b21e778db2a4cd0eb15a27c468759690a918e3ac6d09719e2ec758c71f452c9d36c4cca38cf1b63bc759a608d4dca38b114708598e33c6d0cf1562da3fc8d162296798a1a1654843cff254e304692a5b4698b708a33cf713d2963dc798d336c57c7f8f317e0da2244aad233cef3343142d442c7d0bf0a531c678da234568b304694a2c4a912a7181b43d8b122c85823ccf1fe2e4a912a66831c5ba162547594713e3dcd30c519a2962863141b50b2943aad214f42c3ecc51524f43ec7b93abe9b66087f8db2861b633d4b0cf1a6b186dad618a3723fcc10d31b6588334db2542c856b0ab489795f31a1b6e09855e42b466aea0db1e6a1ae22b63fc11a9f93d147334cf039962334db5b4f14944dc788778b729621e52cd78c73c4e689bb3eba8c10b30b12fc7b8c71de2e41d67146d11a2e47787585d26443c7587927e18938e9fad26d8758cf16236c859a66287895a1471467896d07795b1e63c57730621e48c698f719eac87196953c46c7b97b51c2be314cf1eea591a0af8afa9eb4a6e2da7894b7141c6468db2d219e36cf1174cd4955d)
)
)
)
)
)
)
)
)
(br 38
(br 73
(br 146
(br 112
(br 173
(k 7 15 0xc3a3614b30e4a86d382798db15f16748c9c93d31c11a13e518731a612a998574b593e1ec6253331cf31860359894e4af98e858eb4dc2da334ae8c73ccaf8db1d69f89f97726e0a918e9b8d33ac6d99e23623ca393f0e31d633d370cd48cff05198e5dc624589771950ea294ac98e2dab3a7257436c4e4b698e312b3a7e10ea5827ccf1fe38c758d34dd0f)
(br 195
(k 7 18 0x4f47d8c534a5f427a3eca12faae9330ff58c3ed5f17d16a1e44fc9e94328e574af98e17e4fcdb1d62cc28eca95d3341b4528b33149f0a918e16a1d42e8b0b2a9f89e94a48d8905b49e95d6b4caa7e27a5287d9660af896394518b331d232c44e4af9332868582547788914a2cc144449ca5f8eb1524685b95f21e0a596a4f9d642cd3)
(k 9 19 0x29631c16a668db18a66c638f605b8c74fd370e22cc9f15916a0458f712ccd16a39451a463eca596226e57c1c4cf16e296878ef30c16a678a91b630c4cc2a4eb03d1de7b89f8b531d3705aa6e5f82ce58cc74dc7b95d5f41ee5f87b91b1d66785352c284468679850cd1ee3ac5aa6eac82a4cf1d636c29a968783145298e2d431c678db2a4334728b514a288678cd1fa17e6386796a35abe0ad16e679a6d989b83ec71a9643c8d8f88c358ccf1630668cf3dd4b14b57d770618c518e9b8fb14b29e879d61892eeb09792be1cd6b55d02d55f6b56d0b51661421e4c52353f0ad18615a468eb34c30a27ae7aee17926e43ca5aee1cd67c7eafaae86298b2965e49eac22bab68879230cd34c295331ab52c36d8b57c1664fdab08f34c2cd2359c6b4858ac93d30cae8d390b296d18859a646cc4ac6fa852ca381eca1684cf15f29633c8d8ef5dc4dca38a5aee758568584b696a6e58915f5dc1464f4cf1472fc8d4fc65c644ac86dabec5891ace2b251c9e9675dc4cc5749f8aea1ebbb4626e2ee654c4a7e2ee9eac608726e6797717ea5beb058728eb18e0ad2d42d4638712947b1a60b56b45285d0b51423db120f733c5f8d32340e22a4cf1d661859a16d986b43a9422462b4b514a14234c638e50fa2944f4b5624548718fb19e2d4528639d62cc9f07d90f19e5a8cd0e23140ca388b305256986e48fe31a0e54fc5a85ecd29f54fc75a1e14665446a4634c334468fd4dc32a694faa7e9c83cd371eea587ea8eb0857d4b28e9a86687d07fa6e52d0d30aac81b43ad5918651d37059cf31b651cbf52c69a7a1420a1734750ba18a9a85f8ad1622a443c7b8eb34c0f4c52355d2542cea59470e5033ca10a2528142bb94a296599232547299a14abe8bb97d4355914b04a942234d297d5653914b2fa564b5a7a5b43342cc6286295f1eed69f527a3ea2cc9e90b235e109b93d235cd5759d)
)
)
(k 9 17 0x16a2942be8794716e13229457cd08a523451cc33fc13d2a48691a1525299e0bf1662a50f16e0fa0da5a94331d0b38c27a52c869d63dcd30b496a0a516a57d0f28e14a638ef30c43ca398209e9474d45485d1352942246091a5a99e1de699e213d1de28c7b93a1f44a8d318e16212e2fc42caf9423c4a5304869b613d28621e2dcc338c7b828452d3d1d4db3f431c3a8eb21e3bc4b8c1018e9bab221e9794b3ac15d4dd5925e57c5f9691a6234ef0638b5174548a53c4cf2160478c72ce8794b28c25e43cc11470521e4b304e9426953f3ec12f312be8a92944c9a533cdb31416a6285487d16a67854a1636c3222d451caca7a6345682e8518893c55d6b443d9514b29e51c7f86d8ff3c45a8c395f29e51c778a69a96205aa7e4d4a196e2c63ec2be3c45ba36a38ef21e12e59ca3a9661887a1621e42cd305a912184548b733c8d08794b4f4468478a32244a871059c6295f43ca389ea5e3bcc32a40c52a50f18e6d8ea7287780f34fca5b8225aba15a3141694612318743c368f2728892721e248c34c9188a28d6d03bc5b8f2878a115b34d950869c63948796914236c11e3144d8858db1f4b106daba434699421b95b478912d68ba28642c2c62cc4496a20c4b9521122fc254cc9422a4ef0778c543caf9b608a254f1294cd)
)
(br 154
(k 9 18 0x1e4274569c22e43bc70b0e3944a8699a52da768674ad13a246234568fb3941ca33c5dcbf2d4ed18aac85688b9463947b83e828cad3b4528518518e32b4e533c5c85f9b60ed45c4c88f15a3dcd30bea2e3ac7d87d8db1d68798aa58af85686b4faa0d644fe9e137a654ed076aea62a1e18a3b4ef1eea982c6bb8e130c648cb9b62be36d170e11b67b937045c71a96b88c72c664c1a631ca11b61e5704d49923264c57d57434c728db624b5a9e2fa53c52c6dabe5ad3907b9336ecc199129617724619236cb321a3fabca1e1929b8ef5d49c83ca709311727d4a106d2f264abaa9858c1da638c91a636d0f54c779172f65ac1de3dc8b93734c638db1ca3842ee326759c90cafa992aea7a15d3846485f55d2967593151cfd0ff1ee3c4b18718d31de3c47daee2be988b315f1a63dd2309713236c478b30728f122e618628c336c709fe1b63fcf752d430a5ace4dc5654328e266a796d14b0eb3145ecad5741c231438c67862afab397152c314beaba4f85f94b19e2e4628e315d2da4cc9cb5a46809f48cc710ea783854b1d631cb5a6ecd80ed1e2678e31b6b3a965b4998628ed1e2aeb1242cf3)
(br 114
(k 9 20 0xc716eb49952c27d445ced2621b630c2c6a58ef2b651d310758ff0cf48c5f8d34e411779cb51d63f54b16743c2d487ab23c4ed5d4c68678fd01628d8c73fce12f62dc718fd1b63bcbf028cb58b72fd1708915a678ef34c4fca99750638ff31233c69ab658ca58bdab254d1b15b2c60c71665c8cd15a30d0b16e0b12dd592a697834c2a4db56c2d463aa67ea1e0ba0b242ca18fd22433c6d8b72a4dd1771de4fc2ce50c1451b15a5282dd1b6b4709861fa28cdb1ba21e3bc709a67d82fc8d8ba1462cc4e8e235a1743fc699da569e29e859d4b1a653c9f8c70ff22e31c67a7221e36caf94b04b96730c6d9f69788795f1f60f213a388a95842be638d31f6a19752725b8448e10b48b4a7a2ebba22e43d9510f234fd43443cf2887a7e53ca987d8d351c7440dd8ba588595a5891ba0a59ad3121c253d692c46e88915238bea0ce9a17350f04688930c5898d3c46e844ad25ecad10f2961c2b48dd2f6b082b4ed61428e468b0959106684c2ad254c2d29fa62caa36019e6289b52c9e9e23ad1b5d451c8b8b717e0eeab6e099d0b97d4c28d0b2ab48dd3f55d)
(br 158
(br 186
(k 8 17 0x182194694182878eb1a63cc779923a81534bca38fd2967599230a254c1059d4b614f316b25e3ac799e25a85a843cc90ba3f4e31e2192778cf2b42d4788548548f10f121e67c7eabafa8ea2ba58c2b64a95d43d9503bc7533e2d4a95f41145487196a574b13343344dcc90ff0b317238c75a1e4dc750ba13934c5b9895f50d0d319e36c7f8eb17725e21a1b58912f1843122dc77ba6435530c898f6156d10d58c54d672c2312434b3a9617712a64aba8784bcea90d0c2ad96b2c65857d12f21e789da0cd30a25477a1e3aca5)
(br 194
(k 7 14 0xf73622b4751da2545282d2b5bda2d6d895d2967981c2798ed2945b8ad674254d2856d9f15a0fe56c9b99e34c59cc73845c8174590da1822dc7507f96a2282dc189a62a8650e115a529ba435390a5982254c889933a6c43fcf10ca2942a6878e11fe4fc17e9c8ad294dd46c1533b4778f133c3c4869b6978978ef0c71de43d5b23616abd96d13758c4bcfaad211721e58d7718f54c45d6952c43c76969574fd)
(k 9 22 0x1911920c91d42899a39a5844bd371947d82cc9b95b3cc618799d60bf34c6390f10f051cf7234979e6264c11522965a5171692dc6d9fa0d315b1665f9fa708a595b2c616e3853f21e4bcc91e20878f13047507519234d9533445c0fd4bc9cab635ab095943c7896b3b5a512f28e0dd6dd611612b6c48255612b2e682293213717e7e92f286b18708d31d62a4332ad89925e2fa7690d79422a721662541a6b4a864dc2d28b98726e1fe6b56352c35a3049fa965ad471371f65a5591b325e051dd55a4a59e62dc95031d9f4dc7f8ed1ba9c9890ad9c23b4509fa704325990698798c316e7191a6083dc8791719e38c2c91a33452c9f8f725e3f4c943421e7e92f1632dca920c0c31fc7b98903cac26249c92a042234a9384169296a399f12e7b8fd0921e67c47e8e1274c909532e768ae1fa1ba324590dd18634c4789b2a4798951da4c8978c13c5a52d436e6683850d3cc9785a856ca9a72584cd1928785a91b2727d88d84c8a3584569ba19a09946c3b46ea72674b583b4c1272b187d9f71892fac59435847b4654a1ac3089520991821ba9cab650cb5b8216115252c52c8b8fb50ce30ad99e758db0bf18e4fce14341ba42cac842c67ab6bda7221e3ac608bf19256466a3651ca18bda9625e4e4a1ac6ccb4a10f33452cc68668dd1329c866a5e13a3351b14b2c2609522b64dcb394b097ab652cb1a1e3ac60b821b5f511b27236c758ed0be8dd4e4ce89c9e95842e8374679da4c8308ed304a90ca9ba3ccce92f16433422e718679d636cc11c21750d794a5)
)
)
(br 134
(k 9 22 0x1e6334574b09c23b428611561324384648ca3ba27250ca99ad6e4768c91f62344e59b03f99d38475ad225e5a49894b0a95844bd370978ed5b4bb96312f585390b48eb272ce9615657d09bb3a27ec497d2c21ba382be9faae82d23ac7d9e64bd3f1fa1173f497aa63729c83fc798d35a49791750d9512f1594e47e852ca95842c29f92f04bc7fac2b4a865c45f53906e99aacb2a15927e79887ac23f421e2fcb09fa6754b576150b48c9372d699b11a3b452c584fd14b4dc9cafa56460cac94b2c22fa7eaba2d24bcac9531895844dcfd097ad2a1939655e53145a42e9333125846753903256112e9f83cc3dcfb5a491a864bc2c28797d26e9cb2a2c24e4be8b91bac68c12941173ccd309cada564ed1ba027c7fac2b496350cb892f26256c9b81c6a192f312b0a7e2b658cb09b92fa9c8a1876a72acb2a5a85ac97ad20f722ea592f58453c1da18e62ba66ad6133a9c86093719a0511845c8a94e4a50adac24c4bc96325e04bced43d5b4e47e86ad6150d9504e4e30a136cc11ba3858d0ed13925ea78718ed50c9f85a463c6092f4fc57d335840e33b53f4e5ad5b5a50174dd1da5753f18654c44c7b93729e2942745a8c91a5295613042c50a9b10b499b4fc27d4b5842e2528cdad26959d3cc2b2629a532216e304dd4e40c514665d4b18e322b19b63dd2f0c722e32a174db1ba3ac5a9fac28314718716b450c334d6a7235a50d596e4304798cf25e15b3529c94b246dc9da65450c3b5390ed2723f5d11316559104a8c543c3ec91a861e61c65845c9daa59376941c63b46d8668eb1a63f4b90c221e45c978ff28c3ac9b8f71fe4bcfb52c585595f575)
(k 9 21 0x6d8cd172b09c126221e52d711613325c5a50b4a8eca88d90f2c656ca583a83ecdb1c6174a958457c19e69cbbb5aa595302e99d35a154d29910a24aa7203888a3144c8954e599057de515ac89cd0cf17d3bcd30eab227345a8679fe9195218a1c43149558457c45cd3a9643ca9ae276aea6341b6af9591cd34a1d63fd590979172ceb091b57c57d9713625e548d352c16b22e4dc85ad24e4b0863ab6296324978c316e758ef1b9182114649b638c33e1945f8d646ce177421e2e445c4398752d613b425ead84e4998892d4628c9584b883253718a4bd69654fd61413943c648dcaa66d8fb0fb3cc0c95f4ef0db31ceb0db0c325e19a629520e1644590415c5a508b9472863aaea6144e413e4bd4f13354ca19520cca724bcb0a9e50c2d4b09994fda51a56b431229e50cbe9fa62ae214f1535853326225e724dea7ec284bca919122e3bccdaa650d753b56d1310ca0e1674a99313f452c3a8cd075a96326625472625857d0db1d66483ad47262ca82b4f114b5f42967897d6242963cde10f327e2b4f1182ce8a99fa27eca9da62828cc4a1e3acb081d4ca8ed32462457ca58ea4ddcd1992c228e3ca9b8a59e5725a95f4fd10f4c575026253ca17343283bc7998a2546d88aee8b4b2a1232be9f94b0ca02a456a1e3fd1b52c9f9e276b0aae81f6664b89c1754f29693145a59502e82eac218a9c971774cab0a14654c4fd1b0d5b92b082f659dad0a10412a5890a95842a4758ed2651b0b08a32344c9821da5658507693267460985794b583edc930a334fd314059c71674b08468994fca993146c7e98acaaba294dd)
)
)
)
)
)
(br 154
(br 118
(k 8 17 0x6240f151ccf1de45d5d2a62f62d5590ed9592ba678d29de45c5745f9172cd7552c33a2b4c4869aeaa5ade4cc0ad574b7a9e19e7fa4615313d0db54d0f0d198754d9f5d4ce9a51b90ae9bd25cce9470c48c313eba8ad6e54b0aca96d2816ea99475d59116b0baaa65ad0f2f6af80f2174a99521b4c522e36cf133c3128b9470aea963225d5532b2878c494b28ebd8469e25985186d33a62478a626f85a8c50624df1de98917166a586993157c91a861de059d916155328e53c30c6dabe574971770df2ce1b6aea960df1a636c64a1ea99432cc9885a8e10439a6878db0f31c6574af87d55d53cbf48cfd)
(k 9 19 0x4b93110f15d046a1e6192a34c3f9c61a67784c47d0ba2644687f37c3f44e8bf186186928ae85f8698b551c7f8c33ec0df5645ed5d4941e6569256741a663c4faa65bc5f9fa9b80892b49f10e36cf71be15a254685471b65f81fa1d5a130e6f986a5966059af24e456aa610e2b4b1067479adecf8fa96733a4955d31c296d98b133a069962ae87b16a4349c92a5f81c634d0f17e2dc639fa4dca198691821e48cbba4a0d42e93907a6383e863a7a5a8ad2944f41664f8929b333a4e4d307a06d0fe674212a42a4372c2a72494a32b43e81ec4fa4a51c4941b49cbea5689c89ea960f44e4548d32b5b32d44950d33ce10710c71de26652c1ee639a62cc7085f9de79817c6d16b1590c76ccc3aea6758505533a5d454a626f95a1f45640c733aa19c63840f71de3f8b798e1b59d04f8da9e9be5694a1be3844c4778e12b49d0e101555329e57c4f49d25d850e10f6bb866cf18ca8f19ab5d4aeaa650ca79b62ba70a467e8953241f652cdb1751397d4ce89d37c29636cf31de38417552cb19f528c5a87993e1362647093954cc488d1fc35a699b30a9aea4949cabe27217537db943c53089aba7d4be851c1195f1e66ad5d2725f54b2b2ce99e0a318e3bc6999e50d77028c878c761c3f83f96b264c48fa9435d4df059d7528e6254b3cd310ce8ba94f5f437cad1b4a53140bf36c778f228c37c928f311a296624ba8c724a0532dace8ba03d1e6ae8ef2343f99e628a509e9470993cc14b3cc991fccf2d4f1)
)
(br 146
(br 102
(k 8 18 0xef2be6d87b8df1deac8a38f714328e78891abeb6820c459591b4c514310d13711248d9d1620bf1b630c63a46228cf5643dc6ac8594b38224658caf9777d467ab268448cd0a9e17f3dc878cf4fc57cdb39aae89187fabe63d6d3843ea0ceab633d3709b8f62b461a46ac94727e50c56ca3a7a709696545e418a869c1564b486390d08a0cf1e2d08a59b627c588896741b634c6f9625dc37c9f61c21a6796d13e36d2f6b42eaad9522e8037d697d4ef1c29b857cb4bdaa5837df54e55908793731e6f94b1b69e9b910b2be5e49e9d163439a28e0da645392362ee36d4b675591cd272ba82c68594337c9ba7acc8628e69952d2634ef1e20ea90f6755931a4f4e1254286ce84dc6795f564caad233a9c98d434a5)
(br 120
(k 7 14 0xc51de2345489d1662fc608779ad0568d628c438b12341f52a46d15d304c28ef2d23a82355d15d5a4c530c528628574b498a16a548b10fa2e83f93d26414f22c3f8c1574d291a294cf0679622d23041e8ef2343bc3bc7511a5a4c3147132234182a39861e69195a254d30790ba294db)
(br 96
(k 7 15 0x8b3144f8a91322d421a6294a1863144c826e51c63afa61559294ef0a51327b826e638711126190b18a2dc53ca39ad15d5641471acc352c21e618b74f48d15914b26e9e90d2947b8bf37c246468a385b5473bc6f9861865b90b34c29643c7502faa3aba2969e8ea7e848c7d94b1b49c8a194712a5f4a5a7a614a521a274db)
(br 90
(k 7 18 0x19e3acd3033c5137a50ca5a7a0e096f4dc2b2e689f51c3829b9474f4724e693d52c844f196d2ce4dd395f43fc23c3398e3a84f88f18e33cc6939294ea8da0518ea25e2e89c87525e18e50dad1b56d033ca38ff18ebe8daacb320da30c4bc30d5b1a62eea5a7a3f456b0a1855b433c638c314b2b230d854f44f47990f1b40f63687a1889789f1862969e8a396307f8da9eafa2fa9c8cf15b2da4bc5d2a41854f45d254e1)
(k 9 19 0x3d2ba1ad7c40c359de1685590a20a333c9185d07a0619be3fc778296e18ef28ccf0a3a7a6649b9a6be8751b40cf34dad1147d43a97d2ba29643210a7a4e4a92b43e8c70aeab24a84f4c727207997e2cd590bf1b69e819e23c86afa615592f24f4c71b41b43d0b310f31c8b2941322a8a518626e19e13f33cef1fe0cf56c3995d43c17d11a4e4ef33d4b28c7d9c218e4e41b456c618ef1ec5288b1f6709e61464b85753728e2ee51c8798621c4584a96e11a3bc2345908b12e868ae846a1a1e8869391c228c6d33c25e9b8fb31ceb02d045aba27c8d04faba2e8b115d2b21861457d13f05a54b3dae095d5f4b10c318e25e4f84d9623a83762c559272be9752946d0779ad0ea31d5d15a0e09ad26cb10ef1c26b43a9863685ba1a3c8574b109f27e3a9951592ea528aa6f8ac8a195f29656c75a1a32a8786389c93f0ba878fb5b421e4fc75a9657c1cd21e51a7e2be638eb6b42b63ad4b2bebeaba6d87d8db02ba52d593ac5650d30c858ff16e4693a06f94636939036a8e0daa593933c29e5896b0bab48619d66985f475b7a0beaba618ff02b6879752beb68da0eb5f55d36c752a4c5030d4b2860baad9be3bc30c4c9d62ba17452c85afa15d52ceb32a6d813948c87ada0da13751df55743ea575374f4750368a9064d5d34a638df1d5471c91622b5372964e57d01123ad472f2ae8ae8a94f4bf0a92b417e4dd2327a1bc4f8df25e598698fb24657c9790f30c8d031c998eb21e37c69a6e48d5b2fa51d95384fd)
)
)
)
)
(br 174
(k 9 17 0xd08ed27a5a4fd057cb59827d4df1f51328d819942d6b7b4ad10f13d21e3bca7aa657c4f56b3b47521a1824343c4ed15a1e25ac79b3a0eb52c68498b9a2d6b48ed3f41c2c487918933a3ac990df3044fc705832fa087af25654b3a219e9fb3a14b2e5893b42f2744ac9473b4cd13f4347b4c499d153059c8b9e228e6b5e152d9d3120fc132a59895f4ed3cc3522e47d9c1784e48d38a3977382e69af2be4dc6e8ea053ca334e7054b28ef09da1e30588da45c6eb82a59473424c57d3f5d53140f21d4dd1312b45ac798eb0b48ed3cd3f0ed51d9d04e9c93743756962419a1baa3931314fd27a1946743b499066cb338e1c278466a6e3ed3d3ca1532e53118a5a448c629e52d2a39fa4ab2a32a254774ce9a90a393d62427acc860b12eeb9a28e33264bea18a4c5950a392356c246ad9e5392d493126ebe9fa1bb3a2a599d3ca5b4d48a38ad21e1bd51c33d1721e628d092a7884abea3123f57d09529621e78a7a7687e9593a23b41d64c4af9be5657d43575)
(br 158
(br 186
(k 7 12 0xcd1da1547e8528951e2192294cd05a88a2944a8b73b43ca19a2d4648b156d0f1f67eb320372a58ea649fa3341d63f47f8b552c664698b519e788953b4a9059cb699112aa99da0ed34d4b06d92f1be769fa295850a992a50c5a87e8ea0f352ced06fa9658cd29895f50d)
(k 9 20 0xde9ad0879a62dc4c9da4e45690d0b196b2b636cc11726249c8e10c322e2dc5aca39c21825a58503d0b23aa0d3f469443c699fa624789da0a26742299a4a815b5ec6d96b2c61ee45c63a8660b4a2dc624e10c29820f4369da2b418e2dd3915a624dd037d6950c8599a528294c589530452cb49ad62456c0cf3745912aac97d1772c6a5a721521d4fd1e32a64bca58788ed16f1e2798788ad1c297bda060a1e1fea583855919154d9f0ff1c631e66c9b9c256bc61ba565b716b060ab23c6a9b5a1ad54cb5bfac5a7218234c58cb72d64c443c979da7eb0a5a8768418f156ca383c8a385a5473846d8b916a33476bd24a89cb82070a72304c496ad68a50b791b14a565ed0a516e69c4bc79838e85ad64bc70ab2f696a2a65aced16926e3c4d0876932ad819eac95330e2ce638d338438436cad9a66ea7214ace8fd615f50a91323742a86083d4e4868ad035a6ea7235ac48fd1647683f49c8f156ca921a1592d626478bda2b243c54cb5ab64bc60a722a66dc418b116e3b44c9f53f5852d44e4ce8c684c96a2285919a0419b756cc58db2d6614b18b73042ea1a52bca03853954df506d3b48684c85d0ed25e1dadc95b3ea11a3b46d8e1694fd2d22741923848d1da8682884908a6692a182070a5ef6b0a0ff52cb695b0dd0ff0ac88a6dce1182ee87fbeac2a7214b3b458ca595b1da7d58528e7e96aea83ed3f0eb20c6388b95b34cc39cd2fa0e10a5255370a543ccd1722d621ea981526e96e3b4ad98f0ed1863ec9b92a2b5630dd50c59d4715b1b616a2b56b2c63eca1a721862a48687092a3a9fa2b654c87852a72c484fd5b2b22943353967595)
)
(k 9 19 0x16303cc4f8c553d0d0f2675a532a0756b4c487f95f25e6f57d097afaad9950628b15f4614754e448c18e37d4757c1d5631e656c644d083a83a8b1186868ef5f54b3f5750ad89516a3845d162694684caaea234c6af20669e50e2528262f28e1624a58fd0c51823f59d5f42a63253126e4fc334878c9674b1b2a8685aca516a12f57cb5b3a1bd4dc0c937c7594b314328e1063cb5b7279846db938495174fd15ac2ad215b12e28d4b1d606cccb9be5bc7596b5a4c512a18a9f8186b3ad2a1b2a0639c21745b867c619be0c335a9b95f1fea58a595f3acc55a43153f61450c784be98a9c857d850c93324e57d12a2d466aeaac829e4cc5a54310f2be9fb1269434a9fb3a0ea2342e9a54e4c530a0a1b721a530ea1b5a62aea0c49934cc988ea50c26651c989395f4b115f1395f45d14718a645a510c8164d31922fe4c4a18e348c0dafaa1ecc851d53286ea864a1a3aaea614fd0c12fa4e4588e116a5d415b28e694c55f4fd3356d03c99d6947042862faa59be2dd9d1820b732ac286d3f5690d998a57ca58b4a860c52dc5197b4e55937428cc2995057d850da33a3bc998eb3aa528b50b51331d66850ea190eb236cc9d53e23698a1465fc8d8ef2be4aa960df52c1777354b3bd530b512a3c5430c528686aea025c75a662b6a39bd15f50cd29521897550d3143bc4347892350c57c3c55b37a48c48dad51d751630322b3a1e45d531e29993f6156d19d4c4ed)
)
)
)
)
)
(br 31
(br 73
(br 114
(br 126
(k 7 17 0xbc8652c65742e54f4d4b49612b60ab30663c6e8bf18336d5b16e30c434b18651baa9a7a05a42192e28d7709765cc31c219717e4b8a336d4b43c02fb06494d19b65f8e31d648c5ba8e0b10a721e628bb0d49623144e97e6d9230629323845888d34d1705f54b27254c9e98621e45c5d843c2f9625f9b604f5632fcdb31c75a5e09ea1e638bb23634c2864f4ba9a64bc5f90f30c30c5d8d345cef)
(br 146
(k 8 16 0x1d605d2c4c70c743c1de3142e98e28cbf1c62ba4f431d0f2be2fccd0fb29617e8785750f31c759c20669834fc9ea1e18a384bf2dc09d19a6388d1d62725f9fe3ec71a4621e69887828ca58e325c479472c4059ace3f8f13fc479471ec5386683d93d26a879471a66382c46391e16251c7b2fc43c7894b2be50c27e628bf3ec75a5e6d87f9231de0fb17e7f8eb18e3bc698cb96743d3d15d1d650d350674a1a463ecff4e410e59ccb85f8b31724ba1e29d4b30c564a18fb27a53c978ef0548b9063972ad8cd4f50f1a685843c779120879c23bc890c25d4ad1e21c2628978e111a5488792318a144698f1264cf)
(k 9 27 0xa5a7243c52c87ab21de564b092f54c788a58d31e2a184fca9a1e34cb3859c990ba6e8fb0992ea5840b3584cb8f11a6a39750b121e3c46e8d3186ad84bac617716634d615644fc7f91721ea582dd0f1e23eb5e1da34c1da1755b6c452cde8418be8b37d44cab6c4b82058ab6878708a952c2b65889534c564f16741da624588c356c34d6b2c654d310b93125ec5b8e159c3842cea596b2a6619f68d89f84c9ba5ecb495a18e38c7883885dd632ce789fe11b2ce7fa8e1867782b27f9867d8d322e0b3963177312b49862e4ff52d43050cff19e4fc759ba33e5ec4d8b72fc77867cd8ace4fcfb11734d390b119a2b42b4598c30b919a30c56a1687859ca994330cfb0f11f661cbf4bd3d13f2a60d30559a63754f27abe8698eb52c53c9f9f69c8af92313d52c2acdb14f2be31cd313f3ed43033d3f2a68795f2961772ce2ec4b9861865f8db3ed2f4341592a6918779f60fb2acc3afa9c87f9170ab33a0ed1b6b3b3e51830cff50c3fc2ce51a7257d7b1d6a590f4d41534f50f09f9831e49e89d172b497d059cc39e20d33123a9ba2ce5ad694f4a786696b2b619e718a30af89b3fc6db0618330e5acbb99b19e878fb64d3f15f13d2b259c384449662c22e5795a417eb48f12fa57d7b51c3845c830a5488d1363847f88f30c6684b91733c5fa1e34c38469946a5a360bf1a643c711ba5ec4697d2b55d)
)
)
(br 146
(br 112
(k 9 16 0xaf90f31c61819e6194229c5981e97e10d2725f8c33f48d0d32c418e18e146918b31867e9420ab1421e49e98e5488687b8c348cd325421e7e8cf1f41f6878ef07b90f2a411a0a9466783bca30c22544597e15222c4a88d0ad97e3684f8a911a679a65682be66486895675592c20b319e734a15745744a8a90ae99d254c38559529181fcab17629c4fa7e26e48c878a933c3fc9b8cf0d627cb32342da5885750b48c679771744fcbb95f1a12be6383103fca10d6369664342843c84dd2327e2b25991a4ab5a2b233c2ad3f1632c2918919a643d953342be27e5649b8a143c558af98948cc70fd07a1fa4349e98e08695a31c6d0f26844498d28cbf1950f311a1de31c43ca325486995564c68caac2152704a5a7a668458479524341463ad4b08d18e9b85187143c9f33ca50679614e45d8cd0a111a33d5d26a1b62fc5b95b176a78eb10f1463bc9f95b1862cc28c7799e2723bc3d89f19e43c57459a16638ae96318e75a6e1763342fc4595b1864684b57c1b69f8bb16633c5dceb3ecc5)
(k 9 18 0x9729e799a611675852ce330c434d296d04694a2543a89908691a678b703691a5a4b1025c47a965650f16e14a13ccf1fe618878c742ce310d21630cd310f1562fc5484bd7d142af89a8450ad9663a95f06192f25429e4f50f28e57c7516b2be3eca5284284598a51f6be82ba7ba9625e9e8c75a4fd0af8fd1422964cd692950d0bf1424e9b66080a13046189b13e3bc27a368372fc9d36c5f4c719e34c28e5f8b68bf1de59caf95b2864bcc31fe569e227e2d250ca38ef1fe3cc51c28cd29692ba9f90f3ecdb04cab24bc9f90f12f5a46d8fb3ac5749f9e20c736c53c999e63ac28e3cd591f62fc788db33c77853cdb1de879a662819e25c8d6b4cd90b16227e27ccf94f0a79fa9b84b98e1721e4bf15d0a79a128e4698b5ec28e468b15b4af9433fc574a784dcb5aba9e94342c19752c6393d43c564a595f4dcc314732e52c9b8d314a679c62860afa968798634c17728e4f4a1112ae8a3a966782255d3fcf104bcfd2867b8cf0d290b2ce21d4f27a18a5b49eaba18f3f43f8872ce26d4b2b28785a45ca1eaf85889ea8657cf11a66d82c4ae90b31c6181465b86299e9f8c31ee4684f56929e36c5293f43c4fc4fd0f57c32214aa795d27ab4814aac9476748919e5f85a4db11a2ba618a399e286529e229e51cd33bccd)
)
(br 154
(k 9 19 0x2a636c788ed2be0768b71ee8792353c9b8f12ea57cac93d58c19e7189d1b63b55d0ed4cc3dcb587ecd31ee4ccb5a9e5d466d3d06087db3a714ba8234c56255d51c53c8b87697921a13359c64aea2ea675596b40ed1d66ed5d6b4b891a0c11d69b886a9ecd85c8ff19e1da2e45c4d32b58952c2b22b4d342cf3075a1e18636cb1a9629634ce08eb11aaf9530751ee2ce58cb695f5f435a61c5659d284b68a796b2c65b57d3845c8ef2b436c708d319e2ea1b66e56706757d4b03e8513045695f33a6455902f25c8a96450f1dea99da03b50f1d63bc6d19e34c4ea9e2beac98a9c852c7992345c7b8ff0779922ec618ff2b45c848ca58989a636d1716e3fc779da18e3fcf10779773ec7898aa183050f00b37948d3dd5d021646bc2216beaba11a2b57134cf3045c8b13e2b425c439c63ccc13b4778769d62a652c34cef1d645cc308795f1de51ce31ee3cc758c89da63813e508991368b8c710b12e798ef14f10e28c4dcb1a7a52ceb32445c7b8b196b27a54d0f15357cbe8759852d618253c75aba29eb187dabe64814260a1e1828b8bf1de769b60879851d6bcabe296a9830ad68b15e56327a14b1ee2f2a9a465dc7582b5e55f55d384fd)
(br 98
(k 9 16 0x469fe3ec8b89f9832a651c7596eb081d6238899c2a3822651a8e3ad4f21e37a114678fb1d636d3f46c29e6094325e0a795d2b29b898a2e50cd33cc9f8518c10518a150c388a91827f9ba27e0ada2606d6cd5933c6d844cad99ea793f4e415933d3727e799d609f4fc1d64cd370cd2b23253f1f67995307f94f5a4af91750ce14346b425ead9630ff22e5ad4f2a6878a99e22a64e45c92f08d25e2a45cb4a12f4fc9899aaf89c8a1192564a18f15d436c8993f0d33ac2c234ab6a725d45b4bba9e54d0f4342ee5ac2ee60cd9a36878c90c13c431cf309f2d6afa7e56446d535744343cc435392624bcaea9ebe9da32e61cbb9310cb9b64c45b8ad85f5ad30643d313bd4f18e45c1e63ec75a9e9782b6699e63246e8eb1771ba2dc778eb574a9a6e0bf2c466975026c438732fd6922e57cdb0799a67d86484c9752b6699de0519de6d8c916e7582fc8b9b63ac7d9baa38cf87f1da254869850d31ba3bd5b25e54d390971920ef19ab6ad23ec45cdd50cfd)
(br 82
(br 186
(k 6 10 0x1c60fb52cb595b2866d81362ccc919a548e315f1d638ca9b0ab08a98d29890ab2a539191584ed0a59371de7e87ea1e29675852d0f3b40fb5dcb59533f454cef6153d)
(br 158
(k 9 21 0x43c32817e3bc71a8eb4836d0f58cfd1d63b4296b38be8c4ace50d6103dcfd52ca1ac626e5ac43d6354ca903351b2a44c8ad1141c2b196917d374590bba96296a3961187296c492a19d272ac87daa61c63ac6d8cb97726e45cfd169286e6a9686826e7e97b286b18296c4a1e30ea18f0af6b3b320709fa3755b286286b187097b18331eb496352c11b286bba962fa2fa7d94358443c649371313755b2a456c26e43c8b92f56ca18648e158cfd2b22c8bb81faf4aee63ccd92f56ca196b28e28e52d7d704334648e107e8c943c758e126ead83f5772fa186d393918f5854b0978e33245c8ed1f6a1a1a043c9ba1a3f4c11921fa6eab650ca386eab2ccb4a08d38cda8c928636c694e109b9e61b42c27f8f328c6398d1b6272878879de668b38eb16718e2c2705891de879da31a152152d2b123127a5611392645686396950cdd8141822d6389531327e81949914621e21eb09532d61c143d633f40f22cd0f055374ed0b19fa6746099a548b59691633844e47e989374590fd09b8c91babb92f2faad9432d6f483846e9fa59c4e4cd39a286c6810f3751b56ca196317752c33470871182b4bd24abea18952c58c9b96b54cb08374b5ab625eb18c58fb286625616941fa5ac9cab61fa4e5637a44bc9c8a99fa62460843c552965844bc52db50ca7e86da72d2a1a2d61c21749ca1a36ae08a99ba2c8a596316754cac8192bd8dd56c5ec7e94358da5665e50e125e3cc868eb1631927e89907a454ab6564b1b4a2c2668c9137322584ad8c93f50f1f60679522651b16b087aa650d633f42363f4a9584dd6540c7384f32724bc1de4bc878db56cb489bad61b6385533f43f42c65ecfd43ced0634759c22653915a2d25ac2a68791756cfd37585)
(k 8 18 0x1de36c61830cc4b6a7a4caac20b21b52c42eae2b48cca723ca38c272719c95f421e53c6d9fa2a4a199a12a38c5093f2fa0fd36c9f943335a5172078cb0a96b49333f45acb09c6564c919e09cb4a584c13ac2b47e97d0712c2624c693f694e10a905750c989532723f46d8b913f1fa09f1fe36d691f6a19c21c275b2a8689c989262324cc8b4ae21923fc618c70caa8652c53d612625c4fd0fd4e50d374664b097110f29648c0cf1ba9cafa50c9897169448ca18bf2fa37595434ed0db0f35845a4648bf3849c92f0c30a58150831f64aad20f753c45d4b284db05a4a32fc4e4b495f31ce10bda5e21e64c75a962ee1b63ecaf8f31863ad4b584b89927e81ac7e9823dc518e11de568f1045c7b97752c5a54f1694dc54cbb8c34e4b89fa6e87e852ca99fa3756125e4fcbc9593b585)
)
)
(br 186
(k 8 16 0xb11141723aaba17d0c11d4e31de31ca90cd1860b331c5b8a590f36c7789b90f2fa718284c108a6982a4db1de34ccd1d4fd03aa623041a679826252c9e85d36ca105d38cdc9821941946999a7e92a16d286718f108a2c47783bcd30ca162719fa33cad1770af9923f42e45d03cc953245c8ea6d8cf0a599243c7e8568ba2c435a64982718a593921e3f412a518bb1432be669b633c651d6868254c4a1e4346983f45dd630aa624c39671e287aba1a60f66d8b084a9fa26c75a1e3fc978cf52c57d590644bb96743c8b8cf52d53069a1e3bcc3859d611fea5a661fe52c7586086d1322b50f0ef1322b4d302a97224634c48cd699a3c92a9c83252314b1e259831d233fc978ef50ced)
(br 74
(br 194
(k 7 17 0x4fd5f13f46cca8d28708d346d3d15a21e18e28ce11632d6d29974e434d6112f092152324708a5959674b592f1b413d43c43cf12be52d1b0a59872c2bb9e6ae9da18e2724f4ae81515317457c6193a7084511215f30c9909e9c22ec619522b427a57cc715234cb111726e1b718e879b669409f22e31c439b62dc5d284174e308788718e45cdb1866e9820589a6798c32e42e436c651a612f4f4a13b4fd)
(k 9 22 0x2c24e45c9da06bc7b93eb4a864bc4cd3110f56c58d590b705ba46708ff1ee3b4878fb0fb10f2dcdd4fc2b23f4e11ba9b85dd5b2b25847d9374e59509b9ba5ec788449b12f643c698f1087ac26e99a143374868e11e2c6869830cdd114fd04bcd696b2b65848d3cc2c258c7536c1ee5f91711756ca39c20c13cc878b722e5c856d6b2c61475a4bb995272f48750c594358ca38a198b21eb08b090f565ad3326e851cbd94325e5acb18ccab2469952c26682dc6b487992654669c636c2d25854b2c64fc5b9c28680d35dc97ab658458486ac6878879e221e5ec8b96152ced69419ad88a33ba6e48786e9fa0e13f44e8ed19ad28b0b1a7343347e87eac619a9c80fd6755b5dc9794328e19a3755915919a58d6b03049795b296798c319d3247091ab4b4af484e4cd21e3f413758cb583a8e15a4fd0ed1fa4c8b1959304b0b4a2c65a5ed0d28caee9cd8443123f4dd1da2ee43c5dcb094325eb18b196121eac8468e15a476b4ad6bea0f359c9794312f286b18cd1472b250d9d09f8ef4dc6990f5842c258ccd1b6384698fb4e419a286b188a7e87f91b1770c726e37460a720ed26e3c464aee66d9d56c978a5a8651c5dc4bc51cd69ba654bbbba1863755b31a4356108d25e33a584cd0c11dd584dd5a433a62ca18caac266939565a575426e6e8a18c30c908a869993347e8b08bb815925e50cd394b7759d36258c1c650ddd2b2b091a668750708c1234fd14b2b276baa0cd1ba5ed592963f5990468ed52d0d695b54f42d261d3f2a64dc9e831d3f1873b49887d8d31e29e9473cc32e34cc498d19d32ecd96937434e4f50f1e24c4c697b2a676a362c2070b3ab48dd1423ed472621ba2e53d3f55d)
)
(k 6 12 0xad15248c4cc9794f5844fc7b8ed2a60d32da2dcdd296b086e94b2a64c51b1773cd5d2722ce1e6d88788c94bcb58608991fe4fc304b68b74e456c9f9695acdd4f41da9985c8a59da7992f0b74e50d)
)
)
)
)
)
)
)
(br 154
(br 126
(k 9 24 0x294b737c0971be5288d43c8b98616f2ba638ab11a30cf30a58df30c8b9de0bf14b48c2a93d166469a60870c29c154caf9b610e12e59cdb4f45b94f05e4db54cc743ca38a59632ba57c28d4727a0a310ea59868b84f50f42c9b85e49e8326bc8756e4c295d52cbe85bcb39635e4ae99f48cdb3dc0b395d3dcdb29e30c8ba9604191a54cf718e9b9e60ae95f52c53d0f14b2be65d5336c2a66d98631cef02f93e1de6181ac1ac5f2fa798e323404f92336c71af2ba98f0c98767993d1d4d330414a3bce307b8ef52c9185e48d34cf32165686146dcc295f45c619be0da42c3e9c6588ae8aea4625c15f25cb391715630a7ba962bea186bcc12ba61d4f0c151cdb19317516b2be614db0a39b6a79827786d96b2ce0c3336a594f614ae9be648c281724ba1e3bcc30ef15343cc101696610f17e2de7789f186a58879f554cc136c648ae8a3aa658c16e6455329e879a634227c619531536142fc8baee2243053157c1865754b15d36ca78c91a63122a450cd345d233b419b31e17e79899aee0a945cc352c30c63863a6ea98b3a865982fc6d95f21e5d88b18e29ebe94a26e17e2745d8f6047af26994f26e2ba63aa62ba2f245c69a9650cc348ce1)
(k 9 19 0x8d31a21e4dc61a7a13d16627cc71767086786d98e3dc5d9622e47886d8790c31ee4f48583bc6f98642cdb3049d0ac87995f52d9d1310e2ba843cc39232be2756d2ea1673ccba9632d69e9820528b691a6f85b47991a699825c85b96212513a2ee1e64956f674b1ab25f4b69c286811e5288d43c21c43c8d14a6f861852c8d37c639fe14f27a54d0f26e858f70e311a1d45656f30a18625c5f8df52c919e621630c30cdf0a994a639de14a234a584185491a294be8ae97552cdf0359be52c5f9233cc7b83dd6f2967799e0f32341cc6fa161e65dcc304f8c33cc7534c4f4a393321e53c4cc2b26394716e3dcba9a6798246719eea184c55d2de0ceab24f5ed13a09bab2609315756b0afa62a1806b5649e85510e8793e28d7537c37c639331a633cef3243dc778af99306d2be27452ad61ee27c322988cf08414aea6f96217e2dc8786186d22c794a90f7051c6d34c519be3fc5f9661e60da1145dca92fca191211e21e5d83f90f2a448c6990f29651828cb313e34c1e86d1529c8784698a9b42598272155a11fc9f1526f99e05d9621ac7b8fe0f4648bf116529c25687d9312863cc54ca789d1371e236c2da6d8ff43cc11bd2fa17d2b57521e528a39534c4df05293121e6f8f31de5dcc901b486b3e5ecdf15a3cc8780e651c8d3cc31c8b9b6608614609be3c49734c2ba5bcbd8a353c3aa2e5932c65bc5e57b4dc37c788c314a8799e2fa0ceaf62c631d254dc9c90f33c4e9c262836cbb96353ca994716728e45c37254d0f2966958906745699e1d54b0b388b96727c6198952c366144b1acea9a1e097226a995928ecfaea6f853d6b15315318553cdf43cb702ba27ca9b26b39590fe30ab78a39535fc4f58906199eba86255d2b2bd8baa66a581e27555d2eaa596f14b2a699b0e0baa2ea585d54b3fd233cc1c4628619632b25bcbb94f1fe3bd4b2be2243fd2350ced)
)
(br 146
(br 112
(k 9 23 0x714684f2b2a1d535aaf95b37afa87eb4a1d62fc234328296518c714a43d9d1376540ba1ab5a2c848c9b94b7c4e48b795f067d6f4dc9994364431ca5b9ae0848c59ace2ee4cc5992333e9b82298ed68da10f48c1e62cd9d29495334c28af83d34a33e4ccaf99a62807b48c4510f1de4a8d088919ed299a6f47d02cc679776b4a38da56831c6fb3e3ac878d698558cdc89790f26e5dd4b0c71fea186154b53d0d564c68ce9632be2942a4c3a9e1c13da33c51c71dbd3143e88d05f9be31ca51b41d667c519634dca7a1a695595f421e33c19e36d3f48c97a9e08d17648c7da7e53d5f031d0f67c7f8dcace1a531456a7e53d5b0fb2b627eaf8c48fd33691a8eb68638d997743c43ccf8c712afa97d1d60bf18e33419f2f65f9ee46a4617d5ec6396618e3349199e18a724eb51c1d69b863a46ad86995f0f718b13e255ad0a312afa8ac8f75f448cadbca6153753c1be14457da173419b64cf18f32b6734b107ea8e7347993e30cc495f714234334e6a8e12ac495f8347c457cbb8a798b684d599a3ac7e8ac8951fa2b436b9ad683bccb9863a812a5ed590de3f46d95f6b4a385d82437c5ece095a1f430cfd5f54b15f10d18ac48359892c43cc9f0e698a66c918cd12357dad0ea2465aca38cf98d21e668c5234634e08afb5b048cd9231672be36ca399afaa7eae8548b31d6254528db0b333c6185297727e1be3dcbb8eb0df684bf16e15d1ec7599e1d6618614a528e574b18cd31d370ad96319e3ad3734c51c678f70b30f328e36cbf17630cfd02f659b3aae99a0eb17e3346d12a52a9617b14a51c6d11a164d298d5f53d)
(br 102
(k 8 16 0x12e1e23cc7e96932a6d8df1232865650b27c43c7b86da463fcbb90b2ac0da2b25bc9199565cb693e5dc8599e12351c52c9f9690a590f26e67845986ac87991b2bea382b2619471669b9fe6f8a389e94b0c513e2cd4733cf102256918222c5a4cf564798ae96d2f63f49989f51c5a4af9fe7791a097a9e50c63b8a28652c7143ccbbb2269d59674de8678a19a6b68faa7a0698db33c628ef2eeac8fd07799319e78adad689e82be9b9be1e62965dccf3bc2d26f8f71dea793d56434c788cb8a5b3e31cb699ea383bc7ea963c4b48a59e62961757536d5d0679b65b47fa1a588a194b07f56918e778c50754c733e52d373cc57cdb0df246a1ab24e42be50c78ad2c6873414b43cef18aceab2272ba8fd6641e6cc8cc9fa50d3d05fab252c0c556537286618ff0654d0ad25acfd2be0bb304619de314db1e24a8a18afb3a1fadc850cf31eeac8a1b2a33c33d39434a5)
(k 9 19 0x2fc6d1861161b4ad91a16752c5b851cae98e16752cc31a6798b493d286859be18e27c618993ac51c09736cbb8a54e49fa1e3fc9b81b62dc618955a54327251c28e574db1769f9773ec14f09f1fa31d5b1392ea3f433a53c6d5a4a51892ba9fa6e6f81b6aea7e5dc37ca394a7d9e61371fe9f8c704fd6937ca52ee7782b2798b707790d564c34dc878fb3ac4bca3822c4b8ac8990ba5192f1527585198e9b829e6f8eb0df574b3a6e4fd690eb1be8799e0a78db1ccf321630c4dc31d471b643ccf14719e4dc7d92e3bc1e6618db3acd331428e2e4c516e2645282955928e13252ca314b366619de48c14710e3dc5b8a93fc8d13e2c66789e8ac93d16e9b8ae8750eb2754b21a6187f8c3294df0c51ee434918b71321de5646f98642cd30ae84c8bf52c43c97ad20ea9e9fa077b0a3dc978fd33ea590b27486818552cfd25428e36ab230cba9390a39fa0c44da7a12a30c9ca1a529b6608614779862fc4a86f8ef1fe186469821460f62344f8d31d679826c5d11a678b498662850db912a614be94a14317e3144682cc6f30c528a38a392e699e614a878699de48c0ab186b68da5d430c5da7a2a4ff2b4f1)
)
)
(br 98
(k 9 22 0xac83348d6744c8c10cf186c49be5fc1923854722e1d6a790f0cf38a36d3f30a8d83c8774f68ba6b4c114f27e0ea0a34fc1f6c19c950c2fc7da5e1f634cf37558909f89f9e61b697baa60ada16934e4fc6095b5b49bb3a12f266a99371632cea1897b3aca863caf8fb11a2e8468ea27e56c0a82d08a1ba30c588eae28cd9b9614d2a7207986d37a2be1822ac979175b5d534a9c931036855624d28624df4bcb5ad2a7afa18539a3753f04bc619bf2d66f96f1a63ad691ba0d9ad266cdf1ba9f8b4a86ce8ce83ac79b0a675374e47155f0369d56740eb326cebaa654f29bd4e57d5641d6714ca833c4fa1e3ac79ab69c8be8cba6e54d592622623ad435d40f32eaac8c14dc069982614bfa6e624f353c0b4ad65dcc4a6e1be7d9e63053f5750d061cb58a3324758294df1d6799535a41be695691d6b18778dd25e10f1ad34c75b0a1692fa6daba1461be5acd33cd4f4c4ba8185326a995b36c618d31892a6779175b53315b34a02756936c6eb5a3345a4d687dbaa3246d0c91ba37c66952b69950648dd3ec17e34c6395336ceb1deae82fad3aba4c57506daba254b70fb0df19a29e67cd68da2556932a0df17e655690c13ecc3aba1f6ba9e60db1a66e95f45d471ad34a1e65ad8513e2dc8586497d5740b392f1a6c295d3cd6954c3243cc8b8798d32fc66879aceaea8e2fabaa6e2c60758ba7d88b8374d093121aafadee283245d0ea1b477ad21692be26c5919ad2ada1f63257550c1ba3ad6d14a12f3ac528dd5f40c38bab68ab13229458a1e4dd5b0dd2b65f4ceabe2f2a1887aa69c9fa04f84a0f41c44c8c135a0f451ca1aea33428e50c3a9522e4a99faaf86f85d46688a4f83d8c334a1e4a995278819aa996b326375331a509f714c4a7e8781e8cd1fabeada043b3e3ad4716328eaf8dd0df0df1466e8eb1de57c7eaa633e9f8758cf43c754bb835ac4b8a324ca8f2aeaa3afaae8c297511a2eabe9a5564ed)
(br 82
(k 9 20 0xde95f53c5c87933a33a5acc48710b598953cce8674c49ba33543635690e11921cd54c979312b64dcfd0e1172c499d2faca9c507086192f50d9d0f72f6334a9937025384ad10f4e55943412f2d6608e10e1182ce8af8c105f96254c1b63846fac63cca9a5ea7854c7198298875875abe1b637c70aa6a59fab482c66f8e357c734e58a5b3a176569c24e559032457cc352cca9b93f44c8ad1774e4dd61432ace86d3b43acc48ed19a15b7a4a383326390f4e451c5b9fa624dd0c32e46486e9593841a752ccc9fa66856d0f0e2264cc8dd3b49508b8f31b6384fd0d3a966688789b9473f466b322c8768cd29656c7eb820718db305891c232437cd09c11127e8bf8e117f382224d39faa594306d8e31d6384fd58c17b3055b2869ca1a036cc92c4978ad8e31babb8b497b66c61c9bad61372d663825c63b4e64cbf9371ee37c8b9ba0da66cc11daa99fa2963b44dc66cbba960c73746daa67e82a87b9771b62fc639fa9c88686d1ee569c209b90f4e4dd15a3b4588c10374869be45c75b0e1ba3ac708c14dc374768df43d532dd8518517f0c899b2fea9a1e4dc0c354d0f1d64dd63163186384fb2f62c6a18b3a8e7e856c76b324347d8c3aa62de87b1222e30c50ccd1c23ed396553d1a709995f1d6a5b0a2540cd51c6fabe58cad94b1cd3ba685853f40fb54cad8b3843cc318236c7699154c224c8ab6c2831c5ac6d9a73ea3acc9614591851da3349b92a7e82c96e296a1a7a4e575)
(k 9 20 0x6eb9a13f0645674fcb5a86acb3a1ba384b195b26e7eb2a3049c85a4a59e636c56ca39c20d33ccb90249fa3fc878450a59fa3049c9890db192a39596b4dd0469c636c0e2469ad3850d03cca192f22e385475a4ac96308a6684c59d0e262446cad96b2627e9da1a515b26eb19fa2b654d8906690d4dc7da72ca82d643d592b6625a507d9c20b951c6e8e10698dd2355b694fd0564c128658c51cfd7a42c64e5e912e3749fb2a66862466b4a3f4ed7d41b67e87ba723fc6749c98f25ead8f692f50ca3959086b3a46ca1ad20e14e44c8ed1ba3f5957553d38a1464fce29891da3345dc264b49a151c4dc709311f69e9faae83dcac89b9691ee60816efa9697b53d15f5b4879335ac18657ca989eace5a4b6bda7151b0c70db1c2698c12da2dd390e28708acb8ab59a72fe0b33241866f8a92f6798f718e9795a37434c53d6d4e50d030ca99674f51b1e62b4b592f21a4cc3c49892321e644a592f714ed11b1c22646942dd1b152384146708b5963694cba729e830c8baa62e41fc3796204f9a67981eea594f5a41992f27a6d8919c214b2c656d3d16f2c69c9ba2e89c8b396f4f43755d654fd15309f8b721e388c31c21863fc6d8f31c25ad3d6744c92f0708d34f4fd3b49561414e6484bcc117421e618a393d2966d89e97d1c51b4d30a3abe58cad8a5a7a06d94e26c598a31ec69c91986ae99210d574b69623a8b90f309e8978e2154db324588564c938c174184ae852d3127a3a8d69c61b64f4dc8ba608b13f49504cccf8c750c57ca18870ea6f8f33240ca2da2c46186537cc91c67e95a3c42b2648be82625757f14638aa99b62e9fa2b24a851ca590f34ca196d1fa9e8b690d2c4cd18514748c8783f47fa960c91a62286d21a878a18d33c53d054c6da1e51c8ba7a57c918c48fd1dea597d5741a64cd8509f734869a55641173f47f85b92f43c78a7a29667c5190f0b3335590fd48c953b575)
)
)
)
)
)
(br 73
(br 114
(br 126
(k 8 19 0x28c5f8e116217e6d80fa7d9e52465e57536a5741775f55d53c625312c256c1a61a66d8c754cbd96910b2a63426398f1ba2fc31cdb56d3d01530f5b312abb8479a32d2cb9861972ee2ee21c670a623cc338c32e2cc2cc5198a2fc9736d4b43c65c5388f0b538457c7187f11e2acdb04b9c61a6588ea92511648ce118e0dd46cdb2fc384384bf2dd4715f2863741564485f85f9125889909c9952ba4a86510b224b90bf05d2e4970b1314224dd34c143186529ba274518ab1521525d861853d5d264c517e2b65a4c98c52c4db45c43c30e0be45cb12fc858d39172a64f50f36c2960beb2ea594328eb48a9a7a4e4c30a395f2eaa59b67d82dc7dabe36ca59d6978628b71692864e41465886d1694c4d317e43cc310f23618a224d33b4ef)
(br 146
(k 9 21 0xa795f26a26d0f0a196626d2303aa7a174f1059d3f2864d4fb0b495656c9a8b31767881628685baba2b53f26a8798a1de2ac51cc52fc7182ccc711a38c1c69f95927a878468b91125f81de31ca388b2b6ae9432ea5893d3c4cd11b2f628c3f8ad8b48b095f51cad93d27219f51cb397e8d856d232d257ca1ac67f82fa9c8aca6a3c49e9473fc8d98e34c2467f9d617e1432c25a4afa967d8c714b3ad2f0bb1f634c759de0f12b2bb8ae8a91a6b392f0548cd17e11ace92f12abb8a705c8c525cb187594ecb96752d0f30c52c48cae95f4fc5b8ad8574c71362b42c69c97e9186293f3ecff0aea7e2fcac84fd7716e314fb43c698296c1959314549231a631ceb09f8c33ec63860cafa7e878234c53acef38428e3345d89b0afaba1b49e9f67f8334ff2b638cc71d605888956cb08e13343c457d695742a4b18c79a69e95926a2be1664b8518cd21d4b09f95b12e58a9e87827ab481cc9714e51c7b18e23c8696215f1a64d45d21a5c88d8b918a4e97e6d82ac59a1e3c4548cd17e15a2245a8574a394b1d69a87d1363bc6295f2647b0ef1592ba4d50f3842d4568ef0b518a57420c4f4b51a61acad264c30ab10f31a5a856858cad56cce8b31562be56cb5224308669e21c2366568e229648caf8f12a48d0a595f2d25d4ac8b1a7a878eb4bccf0a1856cc3a7250d233fc978ef1f60aeace36c5c82ac5898ead8cd4f50f063d5b26a2dd0f34d0b)
(br 174
(k 8 18 0x10b2f66253d43c2fc4a89d0bb9672169f9830cd4f479172b497d01745ca1e0569615e45987143c8d0c1a1e59c71ad219e36cdd16717e7d8718678bf1b615a668a943c59c7f3c53f2a65ec54cf498d077a1e5ecba9e230e1324fc7f8ea6e859dad3ba0d32e47f8eab4a7a1ba18965cbb9532d61c6cd9870fe9fe2dc638bf1c24e82fcd09c22246d8dd1e25986b59d2c2bcad2179166b48c49e215b714a7afa2f26855f5ed470ff19e19c38d3f02cc669b63125f8fb11615a6798a19e33465cf298a468c485857d1ba2e5c92a43349b04391733c6d8bf3850f0cf1c636c8b8ff0e32a66eccd9831633065e59743c2fcdd95334ca352d1b)
(k 9 24 0x3fc8b83acc55842ce5650f46c1d617e3bc6991b56cacabe1fe3ad2309796a1fe75a969c8698f116648c978ef50c17743d632f607f98e63c5f8cf43c17638d0b3753f2a60fb5dc16e34cdd0bf3ec1b66858733ab48708ff1f6bb97b1e2a381a63fc5bad21fd4730e43d671891460a39a65f8ff59cbb82ce5f88b98633ce108f19e69ad205c8cf624a943d4b0cd1c231c6986eac218e34c678558d3385890a59c2334788d32c42a4708d330d5b0b3869b3a3c4ad13216743c59cfb585590c33621c26c4b12eeb18b088bace58d5346c0ef15230c262d994718669ab61e243d6718954d1b2c621ea5aea1f65a41e28d90b1f69f80e32fc678b75a46e8bd9e216e7da363bd47069a36b385dcac95346d175ac0c393223c5ba16638448ad1561c45a4b19673c4ff0b39fe7d8d30c31f634cef0dd45c1612c659cc31b67fa96a18778668cf0cf186778618ab2b45f9e22ce36cb18c304c8b32ce58c5398e30d0b16e2c22b42c2bb97b2dd592a687828eb486f4a92b28d9867da5e0b09fe45ca997d3742f69f96b2ce54cfb1672a616a384ff050d6709b56cff67c2fc7d8db4fc45d7b0c49fe25ce39973ad4b4e53d0878eb2be9f9530d316208b91a698b153c16e34c67d4f5f456abe4fc23c2ee6857d2be7f93f52c2eca793f3ed39048cff5a42ce38cbb9fea585babe1895a54f0734af98e4f4629fe9f8bb93f3ed4302f6625614fcac8c32a6878618ab17b2fca1a9657c27a878a7abe89854d0f45c27252c8f2866d8878146538be90e25cc352c23cdb27e7da5e8684c55f1592a609918a1f4d69da15912e7f8ef2b55f1f66f42ceacb3a33e1f6559875f5390c31b63145f88f07699d0db67d170359da61c559fe518698e31f618661c5f8bc9da7f96a2ce1fe57c55afa53cacaf615f2ee7f9d61b60a712e5dc769862626d9fea1a9643d35)
)
)
)
(br 110
(br 174
(k 8 17 0x993fc7d9170993b428eb384fcff334c196e1c52f6a78b497b16174464875a261a63ecaface0ff17e4e8c960d470ff17e08d35ac49b538a5842a49943c6243856138a3047fad2a58768c18eb2343ec758cf5dd3f46c4fca387d9822a68dad616e27c36ca59421d642c6d8a310b2a49913722e2fcc93f40c3969255890c56cd3f21654c9e8625690c4ba236cd697b2ce5a4ff19e2c230e5a5891675dccda7e33a5dd310b0b0e3c487a7a21ea9a360c917ea393127a7eb2a0f74fc7695327a0bba1e5a54b0e2a1e3055317753c38d3f46c2ee16e8596d4fc3ed53296b0852c7b9320b4ca93d3f585)
(br 134
(k 8 14 0x7f8973060b512a7844b93e234c4a7e32aac84a8b531a655531590c5152c282a4629da2c25659d5f41da6154f2b6b68e29a510e27430ca9855b0a3a88d0ed11a628952dd390b68c715638c5a8c33fc53c5a93f1fe7b8584b48fb266ca83a96a18e3ecc52dd431692460ce29c988648cb9b6a58a78c34e50f0cd2624e4b70c727257cbf0b70c2a9656ca798936d17052d0f29e6d8674388a32e2529927b83ac7b94b192b4a6e7e8759171613fc18e6d8b722e3b4a117d2344e84496a254c1)
(k 9 21 0xa789d16a695ad10f169192294e6a9eb884dca5952b08d68cc8d6b0ea7a7215f0c50fb36cc5a9e99831e87aa630caf91752c2fc8584dc8baa666c6195f52d690f494a3ba2e9ad4e4b8b0a3120cf0f630d391647e82a86d5f42886508b0da3a834c63861a864c88a1632d65dcb09323622b67e82a8c14e45dc7f98f5848d16328e50cb09592d63a9891a33123040c7b22a1aee21e3fd8358c624c8a8e28e5dc5dca398f1fea188bb16b085dca19634e4f6961565ad2fa1fa5a5c11431fa56cbe82c65ddad2fa235395659909cafa3f43f443c5b8ff23423589254a969408d22e9caf642c5ecc395934a58d4306d93728e45d5b2a67e86794319209b31c1662ed8943cbd8eb46c21654d0f13e7e8ad9465484e4c68fd5dcc486958915a3345ec66a723f599043d392d63fc98ab650cacbd24a94a31212ab38fb16350c21654d0f17e7e86f436cc79fa0e11b6638cf624a904511a54c4fdb131267c2dc989d63f456ca98d3262878fb1e24aa36ca87d4750619a65ec4dc509671fe3ec6185f8ff0da3ec148a1152569c210f2d65ed5915959c61d631525ba7215b43c638bf19e2b67f93f46c2a65dd0f1534dcb49171375ac2a632485a1e2365fab67eb0a9e850c6d0f22863284505f8b722e1322850f2543a8456942ce58cb5952f282ce9c8a9132a59531825dc2b69c89918250da57540c72c22a89916a28ca912a528063ab6d29672551b16a50d950b58619536c51b614ed0b093a4f427eb09430a94e4272a18d69a55846089cb0a9e853c285172dc28e4c8c130c2864e4a78bf27a1943e947164e10c29171744c9527e96a0a193f62428c9f0f254ca913f06214636d435c433ca99431396945a88a08d8a736c85a9e2dc46d4722e21e146548c10ea668858db2fcfd3156d)
)
)
(br 118
(br 165
(k 9 22 0x16a1792e24f9e662410e5dcf32366155d06682844d8b518a3345193e608608f31462244a84695314653a461fc438668c514e4b9a60c126cbb0528b51425187f0285232d44a89912e31459cbe8c5146609a62b6648ae84b8fd2baba93933414a2d44a946284398cd12e3d97e0a34e44c91b226678628b90cf07f2661cc4b97e3c47b36d170558f34d4ae8609861e62360c35dcc791750cafaea4f4cd1d60ac939123584a31165f8eb17650c8d9c20a118abb8628b529c43821ca31391fd67064d3527a9c8cfa368b81829c91b45c63029d391893cc43ace19f6243591b1428b916679fe21a31418521ad3abeba831e1c56769c6298906457518a3846d9b959ca78bcabe29eaca6a332be854cc314622e6da1a2f665ca98adb4a5d53d4e41612b669ccf17636cc298a19e3fc648e319a26d750c48db30a528952ea9ea36017d5328c334b313e4b8a710e0a12c65ed7732e618bf0574a117e2cc6295325c17e3da2e6d9fa878bb825cc3ac258cbb82d58959cc2a7a0cd1922cc67a1e38c38433c7f98a3acf32c2aea7e1a70eb314755430db16a254668c51529c8d695f22e50c5498758575021e529824b8a74352f)
(br 145
(k 7 13 0x3342296704a86d31287aea0d32c67e9132ce2be1e42eeb38c8aea785351fa9caa65749883acfd2fa5b40c73f43c2698c719e195894d55d2c2a78608e7985574b882d657d892c25aada4e53f0af98f34c798a315f3fc5d83356d4fd43)
(br 120
(k 6 12 0x2369f8af836c7f8cf46d3f57438c6d96d1fe33cb5a7a4d445d7501d6629892daae93d4fc9a9173cc18e5657b2ea97861c6d95916d2eaaf95345c3cd2f16d3fd43)
(k 9 26 0x10d27a56c5749c89c84b1462d49f1392662b44e4c52354f185054d6d3bc8b9fa5ac46d2f07595b2ee614a9a66b09751832a6614ce96b574ac8b5a6a1fe1fe56ca795333c668254eb38c3051711b17512a4d4679de18246cb58b745cd31352b23fcbb8ef19e56cbf4e434c7f8ef2361535d49a8db2363fcc110d16a3fcb191b26a988a550c43419ab69852d45f95d4fd5f0b3167199167614d0abe66d6d21a2b65845e47798930e0869a63bd770ef30662497b2e61d5b1792b6b58dc8adb22b386299d0e22b66a4bc9cd33a315990dc8ad112ad98934286abe15f56d6135aba98d1fa19e27cc486511a0b530e624a9714cc8c8b4a09731286aeab697d4e4b88734b08b30be9751c65a8a532a86a72ac8cd861d752be36c2ea6f4c9b2261c62ace0b56e4af99d10d0c303d33c3095ac8ab25b5392c60d35d46d9fa9a95d0d2967584ce9390cd2c23f41a6bb91718ed2845c7f99a4bc694cf1b658ca5065c7e8d35dcbd96d2ce9c96a1de34c7e86488a1a64bc9521aba8979772ea66c5dc979fac2ab63263ac6d86dac663c4bcb09920db23656cfd2c24e477864d7730a4d49796d236e090d6442c6e099521a14a2d58726af08f29c121ae685398f30ecdaa60c92549a98907eaee6243f56318959ca98b68f2ba8a9b367842da255755855d4f415f4e44062e5394357d2f25c4ac821a9c9712a6ad9bd0fd2c21829c98a6d44e5a53421b675ada16721ab09932e2565850694c10c112a1e44c8a934c628e11b60c15646d9d65b5391332727ea6a5754f19517b16e3ac718e131257cb3ac216e57c70ab216e5ecad98912f2f6b38bd8bb9deb08cb97758d3d0afa725842be2c2d29522be86a5e2be6e58915f35a30e5ad616156d16b0c9056cb099a468b399262a3619b2ee57d1b6155d4fd0f)
)
)
)
(br 134
(br 117
(k 7 15 0xaf95343c6382c45aa727f8c50a52da4d4af89b95d49454ca78368fb1a61694dcb18ff4945aab26284dcbea72ba99e27e52c2949f8ba98a1772953d33c1fe52cc130d61053c92aba5c4ac846ab69b82e826cb52349a85dd4f19e5a4a598a699e609532e25d0f0c534c4e55f36c0b1977565372664fc152618db52d2501eca111a9b94b1b634cf338436c9c8b52d20ea31c5a8c118a9b817731ea793734cf33dcfd)
(br 112
(k 8 19 0xff2469f93d018e1fdb31465f82f66260b254368a548c7da7e16953c4f8d896919f362c98638bf29ec4a7e9b832a4aa6e6983ed6116153c5a56d4cc3149f93714e32428cd289fac213ec297e34d4b0b3a969a9e62ee2fc698f315b048c791566696717e3cd610bf1ad18a2356d57c59caf9f69f8669830ea2355d0bbb3e59cbea6e4d421e34cb1a6eac8518668a31f62fc628bb1b6878798bb1a69ba96928bb8c29250a730aae8c2ad2a58c715d17e1252b679a9643c7da6e5b453cb5a6a13543c719171b6a98574b089aa96798db1c63ed3d3f448c29e34d6929657c62a2e0b0a46ca9252be314a5a7e3ec2b25a53f14652c628fb3fd43)
(k 9 18 0x53c998494aea9e18f12e4f8ba8b55dc30a608972c54b14f2ce9997e56c53c5f8172628b5146a796215c4f98e1622dc35a2545c4b112ea5862ab2624bf05a89552cae8cd1363149f0648c50ae982314bf0fe2dc8d13516a1d46293e2ba52cb153d170668c527c2ce64d4f27a4699e2a65b4a795d18a2cc5f85893926a324ae93d31c56c2c49aa9e18f25e2cc5f25d970cd09e9952842d2509822fca50ea2be18529e50ca52ea4f52f1356b4c90952c4294608a732a50caf98a8b84cd4f2860a317e2e4b113e66c25cad9970a329d2f52c699e615329e9789d05389c8a792e584aea1e628c928c25499829e8798a50c9730410e878b134cfb36c2fa24a4d48d0c14e458a9e6449e9592ba1822c45a84fb1e0b55dcc78cd2fc2ba4948d1252c54f52c1825a54b0c791aa7a6e0e6aea4a89d30a1f62965589e8d2a8610e58ca19352cea594218d27a5092a5282a6508754d4328ac8a71665283a93a1e6296a184f9a64a9920a513a194ba895324b1050ca51a66097224a0b19532d6529421944b8979562c4649fa0c927aa5a862a62c4608791532543a9a6669b67b813e798c319532e5b492a1e48ca903fca94944943f95aaf81e62c456a7e45d231ee34a5d492a96a18679a61b60a19b63cd690710da508b51ec43ca59862a430c878106d297d29643d3d1ad5b4b508b90f4f4a507fa9648c87a6a13f2fc7b8c32969291a24a0a2528368a52345e452c148c3234398a504a94e31c6d1171f444852c8d1a6b196a58813953ca5afa2353530a2e9820a7997304598bf0c12724f4c710e1972eea595330d0f0a794b304588ae98e7b8b7053c6da967b9e67e816a91a7e0834f42a89f93d2c23e86d15f15252852c9fac26d4ae92a2a657d3530427a584a5982ba833e4f94f2beb48918fb4fca5a8617711a2c4b695d4fc29e468ae95929e50d77336b497d1f603591a2c4f752cf3324e3)
)
)
(br 154
(br 126
(k 8 14 0x9f2665ac26ea583dc859893054f28e3255d0638b31ee649d630c30c64854ca78f70490ca2343a86d574c93acef0c8aea58cae9430c153c14b58caf9532d6878ef30c26e24660aba0bf5754b3cce315d14667c4f8bf0b8a9e4f45ac4794f54d0f08b942af8a58bf21ebe8b194f17d19d27a8788797e6088793d25caf8a98cd96b392a784babec282a6c3a1e598af9d6649b6045c7da4618e75abe2be43ca99430d353d635e49e8144be8e097d0d361ce4a9e2f2a9a462cc758919771d62a4c9574e1)
(k 9 24 0xc28c10c12fcaf8ef3c4758a58878b194b28e4f4254a38f7234e31e20c358cac8f13acc129443c42c7d11a2844e9722fa1bd2c6a5a7a70887830d3d2464dc7d95f28e92854c9e842d4f27a54d6330457c9e96e50c4f4af9431fea58b696316d5f4a5a727182fa3c44f9825c4aca964ccf31470cf52c5f4b6a722967889c9e67582e4cf1622dc8b89512512a758679ee26652cc28418874f4f334c13d5d4e312a11a42cf30e350cc901624cd4f33e30ca3ada564a581eeb3a963fd3d49424634c63a4a79843db30ff274618195a95f41d6a78c35b539384b515328e1de11a758ae8eb1c2a784e99d1f6ac8ae8fb17d3843ec4e9b634c2ba678db28e53cac9d6a5a4a29e0cf2626989b9d6ae831ccf8eb4dd59028e53ccf262cf870af63ad5d0758c95757515d5c453c45d7b31eac85746d88d3fd9b52cf301b63ece11e6b3afa274b18c39b518203d36c708cf5b43e8698ef23416d19ebe96b3cc778eb6f4182be8e12754f2a65653914b1f6262698e150cc5048c599771523687d272294152ae93318d35a9cbea05499e116918b3574a38b1a7a6c49cafa2c61ac6989f09f1520f4a16e433c5d89f0cf34c4e8ca17d2663698d64454c5982bebb8c3494cf06988b0844f8369665084f8925a8928d18d313e679330a11762d4c564c13a48d672b25e4b6b3a163112ae93321e53c82cb697d4e56b0c350c2fc998d33cce117229667c7787b8ae8b52349990b3ccc907f8648468a91e67fa962ea52c2a6858c31629c854ad62ea64a1e156324d338c4ccae87f1521361cc9f0879922d43245896624652cf30d324652c87952719ee31418f1e64686e553324e313e3dccf304ad)
)
(br 146
(br 112
(br 174
(k 8 19 0x166ac99a19e0d4c515a0eb3146742d27a4a8af8af95952c9e891891a8e52c679661a70b398657da1834cd9772b2bc90b23428e4f4588a92343bc28c9519e2240ef1e63689b95943c51cfd28467c109122a43e8858b306e27c49234cd15afa82c94b2be27e51d7914f16227c6190b5642f6acb5a031d791126685a2b5f571426e57c879fa3a87b97706d0aa0f43a8e295a3353f0b105a1d459a8e4f431428e52cac94628e19e2cd59334164fd1b442c598a119a3f456b4246b9a05088d4fca316611a5d8918bf2d62cca594708d21e2c66ac5992ae681e69f94b28e25816bea5093d3347906390f1b4468878c733c598599761372965087d3ac18a2846983d1b4ad15214b2842a48d0c317e568b13f57d)
(k 9 20 0x5dd4b31a09511a50c2554b33456cd0b3a6f5f505495f52cad856c8d664795957841ee30cfd31ad280f2e699a28e7e821e46baa734deb4a0c30da0ab0da9f8a596648c8d177654791fa2b42dc0a48d1865a8596b414a6b4ca9fac280f499a5498566c12aafb5a62459c8d4fc53d396356115f075b5a61c54a9e1d60f419e2c95f1ee0ab1acc4a9e5a8a79fa22456852c7ba465dcad8618d891a2b5e92a5615f47b4f08bbb9a1d60508b11ac6196a29537236266a389b88d18434ea387599e43d4b70433c4dcb30a599e2967598a1d431c392298ab1ac33cc32d434c2ccb52b5ad0285f50a5933645c115f166d69cd3343e8735371ad57ca598a3322bef68d35f59d0a31a632a67448cad9860e31de21e3bca5675770bf139296918b36b4cd05ab5a5692a17652c35a07b31c6790f1b4b505386d13e23c5996a2848d112be85a89f05584b14642c9c98e34e678da19e4694a14a4a8b21160ba5a8d312ac2ab20cd9ee5a8c506396743c31d5f0872ce48d4f0cf2b657c91a8e50c2fc6386645d0c72c5894fc57c53ca184fcb519aa391aea8da0da06d8b715ac1a7e5f46792353c0cf163356638da9f831c2ca7e91abe05918a3ed3f166a1b5a06d6244f86396230c27c56cc32b416630c3515a468638db3f412321efa91a336e299a5488794f1ad4fc7eb0ab68a3831c3acc2a7e34a615a156c2eead9832fae68e687fab630d633162c61eecf8b19773ad5928e9b8a182a4518eb1faa39431593bd1b0368a91b6b0a7e7d86744a8b31ad584f304aa8e584fb1b60758a726e54ac265c3ad772c615ab399e35a09f8f362cb52f6b38d0aee58cf752d3d)
)
(br 102
(k 9 18 0x1422244a97e13e2a4cd99e51c5884fd5f21e28eac8468a50a715a08d0d4b30fa588610a194f28eb69612e24484685135a294c11b430c7f8a508794b2cc9b8a52246385d66406d5e44390b1756545d10f19e5ac6545c98b584bc9711f5336b691a0c2079584890ca52952033d3f43c699230cf1e6a594f0b351c9b91a1fe1164dc5991a31d6957411a8794718e09f91a62d7b2be50cff1561fe46c2fcc73cc9538c234a39430574b326e469e628612a2a4f329414f3cc6091a5582ba1891a50c234a92c416748c9f112254549a62dc234448a933cf715d18e2fc69843d5d15d14766d6d2be34c574a59ee166174890a218a46c459826785094a2ba31cb113d05991a50ce31a661856caf8c5284449fe7882a4f723615f21629e7e98e0aea964f4639facb89c93d27ec389993d186439670a593927a7e9a52da7ba1e063a1e5895615d5a4a396d079ad2a193d3c456c679a66d81b44488d4dc0b093d2244f91aac94f43c4f4f132a11a12e57ca7aba29e50d710e2a6e4486984494330c95143655690b4816e46aee5ad5d177585372be18e7890f16929e57cdb4fc4bc4489f8f74dc46c9fabe27a51cf1152678bb8bf137564a794328e2664fc27c568fd2fc28abe061a6eac95f29e878f1294ef)
(k 9 18 0xe617e23c5b91a4a89711609b93e5f94328e78853cc7a6e51cc53cc2840b49367d9622fc5093a25e11452cb113a4a82b68788592f13d43ca13f4750a39f628e55831c6d2843ec4f43eca39fa5092a13d10e25ca39fa5f94a10f28c978a1ad213f25e3f4a597e34cf31fe1462a451c25cc12fc2ce57d3f2b22daa19fe34c4fc4fc59aba879f66284f4878d30fa7b814a5a45d3fca58d315d43c6398a5c8a195b27e28e0ea264529822ec1e6588711365f93a789b60c314a1f62c2694a795f4fc25ea79612ba564a1ad2629b67782542b9723141de56d4721e61853862a1e29e3dc878b934c789b6758af8f11613921864bcb8ab20db2d234c7884faba5081d63d89f5747144f9e25484b9721d63ccb48f15b43e8ba25e07592e30451afa3e9321a61fc5185754b25e788789822e48d31418e25e52ca917234c3e83acb92344c98a3dc1322353f2d252c5b53d3c4b50699de5699e17e0fa57ca1a1629609552d0f30c6982343a8b31fab884687d29427a53c61a1e0b32d45288d3fc678da15aae843c7d16e0892d4c319e047a7a564a1a1633ca531c4dc468b705b91a694ff25427a1b44794a1ee4683a95a5483a8b10438c71b45494a0c35a49536cc116914a0548b552d0f28e2fc778a530c6984f4b533c5f4db3c4e3)
)
)
(br 174
(k 8 14 0x15a3c41142a4b688d90f182789cd1d57503845c8fb51d691424c49e88b89e9477d45c8cd069c7b9de9b86da1e52c1d69b96d57cc90ad32abeaea7e86542ac858c31120a993d3bceb13e48cc91727eaea3280db64d531c25acce99536ab4845c799821e65c937734328c96142fc0c75f4b495b4dd4f05f982a38bba6205f53134cf316e54c61869a8e7784b99208d99310e87a9e2fc2be54c970c145c5398752c45c1425f9951deb48b48a322e3bd5b51cdb0a39de1b6a78fb0b73240379deba9929b94b3acc5)
(br 126
(br 112
(k 7 12 0x57cb581b45694a16231c5b92aa9ad215f2a6529ad18604ab266b48db1e57d6952c35ad88a134a0a92d5614e452c67cad85a4b09e654d4b2c69b8614c996152c30a654bf56ca9a2e2d20ada96529c1694ea99551d3d0b099d794e2835adaac2a799514b51cad9695f42464e499854ab6614599692d56d)
(br 113
(k 7 12 0xad93d4dcb498e1f68d87b94f52c12a26ec2ad217ea581b53d234c112311b2fc32e4e4ba96152c30ea99692c29ea1e27a2fcef30c6142c8a909ea1e2dd5309b8a919aada72064553614a55844c56315357ca188796353d0b05485109528412e528953042844a9621950f0afaa651c778b12ac2d252cf712e7d8368952fcdb)
(k 9 23 0x2c25c41b5255694f42c56d2eaa385a4c50d28bb9b55a4954f4c29752e2a583dc6389f2d417e639173145a49c9610c127c9553c2c44694f1390e633ea798e25d5b1311321944681864ca6245c4b98a0d30ea254468a50a52fcf31172dc5a45288d095284549866680ca9eaea2c47b88d854ac25c4b6969334c93bc1943681614f4448ef29459a1e5484f44a94a508d30528d32542283087d94a28c2e852ca510f58cb5a7a5b4a11a508705f92a52831c5d0a50a9a622a6a5b727c495285852dab48145a51562d2508afada3a97d30410f3dc5f8c710f295852fa334b114f28e6946d56116316b2a4cca7a28651c1d354c7db329e8afac22be585ad2e2ba856cba99d43cbe9696542a622ea5829c8b8a9a1ea5ad2077a1ead94b4f432e3dc60a960c70b454cb594b22e36a7a5094ac29920ad8c1262a7a1e13945d4b14e075284147284a199319ae290f0b6a8e064a5e6b4b1962da90f2be56c51ce2a96be8da2d651cce8595c44aad213351ca592f09743cfb07795f34c7d90f54c56d95046c9718eb48fb0a9ac229c5f9174cc19725eb4a9e98825d0f17e61c8ba9615b14a509b94e585052c8f1de518fb14b2be65543087adaa9aea629b60953dc2c44798e1d46289f1611ee16e46c6943a99d2fa6556951c3dcb1864c5b8a3615694dc0c994a9797b12f16e62b0a58458c998750b48312dc698a33156d53c30ab4a7a12f2cc6994752cc91a70d629c1925844a95b4cc9e9393bc17151d692be9794b30c14662851cc518527a6497d5a40b154cc528e2666492f57c2d24f4a119229d4b36ceb)
)
)
(k 9 17 0x11b16e45c7f9de38c8d04f95b0ea798469c62dc618b491721e6d9820e31fe3847795923454ac214e304588650478894e420cc12a44e4b092a1de342564c8af658d99071a962fc9b90f0831b654961694a504790f0f236c44a720e69465ec7b8c73844e4358a33bc2ee77852ac22dc97a1e34c7892a11e43dc117b2c65f5996548543a83a83a92a1c65b4698f71533bca5a1e2c625e2dd0f1e263821e778d356c15477aa65b59f6643bc324cf9a61eea5952ba86785493f036ac25d4f32960ad5a4a5a867183a8891c108d13ea58a5b0a5d41d446852dad2eb029c114a296c29c636830c589c60b70b71ee699e621e6182dce33248d185174953041b44a9170368a50b123d3915a0c47989538ccd0a90a95d425e62c23cc592a3ec54ac25b835ad2ad212aa586d2ea7985849c92f32e624b697530a26c6d16e0c91c64685d254c13ac61419e5ec75ab651ca59753cc9789f9472ea63d433c45f41d654d3730e9c85f9870ad2d62050aed68a9585374fc6b4c48b715ab4863d4b0f758c9f9890d68618bf4e4b59892349505283d4e4a969411710646875584b396302948339a5f5391f650ca90f71d616e288fb03ead7a6e9c9064ab2a2b65641af5dd3718b31ea59a54e585384b5)
)
)
)
)
)
)
)
)
(br 199
(br 154
(k 9 21 0x2ce9e975152274568a511a2c54b15334a4f416654c7fa1e5ed4b3045ec5fafa0a5a2650ca9982af8fb0564a593d10f5d4c13b4588a53c408689e91a2b4aca96326be98229e919e61be2b45aa162c40fd5dc2a48d45ca39130ad3bc234c295357c1673f46faa6878a190f48c22e3cc5691a27c57d472a625c9b3b42863cd170c11666f9e269845c4f8ab22643c778b9216608434768a315343d7509b07998226c9f12e30a588da37a5d48794a16e4e9be6284b8b713613d3f50f08589745cf31f63dc50c5b44a8ad304ef17530a326a5852ca99da2b41754f4deaa652897262878989465ec3cca994f2be2ea58c0ef6e44baa63cd85294fd37cc910f044cc12ce2ce628deb22a985e4ac8e5947312ba9da29444c2a8b32b54b14f5f40fbaa687aea3fcb5abe6f8ba86995a0a658cc51567d87d94b3dc22e304a98ba9892ccdf0519be628a505650f22cb53c454cef10f29628c5986987f156304468a53c428cef4944dcbe9231670baaa65a8babaa3eecf85aaf21fc2d43fade5eca785e57524aaca96798628de96d2fa21e52cbe9826f828cc531a778b54e4cf1b927a324146438a59332343d90b0c491a42cab07d11a3a8266a99770ab27d7510f1a34cc4cca313e439925689502acdf17d1471764590d304ad29437c558952c443c58d431e652cb504b94a264a59720c11f4f10234bd9be27a5d4a994712e79a9648c2a66fa1e1672eea58d32c663427d5f2462968790e2c64f413d2a66fa1e2d6cf9335d42f2a5b8a3e9da0bc9753054b163179087b4a9e982768d32167e9c619e2cc368b79e64cca18336dc9d108486858cfb14b2cc7987da665a85685599e518588cf37c1b4868b51be0fe2ac8799e48cd3052ca316a6cccf3152512505a835342d69b930a568c537a0b199e62afa5b44ea7215a6845299530a17e50ce59660dc85533eb3a961f6b1a7a51cbe9fa2de51c6b54b714e1)
(br 146
(k 9 19 0x1892be65cbba9e6443345f8b71ad36c6f836d932661b64fcc28cf3c43049cabe30e91a9e4bc2c4cd87fac61b664cfb06fa7e34c77abe48d4307144b98361d3910f1e29f92f1b930eb3ab624646c6f4d0a9e246af8afa6617e36c99a7e0f12be33d1b56d475b427ec8851c1c23c4678df6b53f3422a55f13956d6d31a654c2af21231e63acde999152a392f2c60d69892fab3a965b4b586d8cf246afa72ba85f88b0b20e10eb1d4e699940a7f4ba8da62867857ca59371acc509f34c2ea628cf67c3ac6992e0d31fe36c878d625c7b9628682944b8a319e6f8d30ea8aa0f435a1d4a31161ed5f4d69a6368ea88a7095a27434c1d4137704e69471b57d12a7096a1a636c14a33cdf1a60a533ceb1b6368cc93a13ac28953043422c44682cce15dc1fc5599e30459cbf9910db1dea5a1e0b314664c9997733e708ef4dc35e67abed68a504cce11ee3bd3713764595335590699e61a119eac9430b19f619e51cf70a31be79a961463dc7f852cb7b8667a6e36c4dc5b8f728e2a42fa6796a2344a8fd16710b4dc6d8cf56cd33841661b42cca51526f8f71992ea2354b0369c29b99a2162dc1d4d297d36cc10d699e3046d97b28634c28e678b1334f14f478c4bd4f2b659c58c2ce62497b2e5dd4b0a59b699869a6ebe81de6699f1be59c97a9ec68468cd0db3053d06f8db18a17d314c68ba2fa3c8cd53caf89bab20629be64c6dafaa5a1a1a61a62745a8a53c4564c16142c45a89e8999bf25e5298232a628af99527a694cd25569)
(br 158
(k 9 22 0x5ba1a528751523c45a8d68952964c89784a90d5a4b696f2d62b6a59a728612f34e878f758cfd0768ea6846d8f116b25419e384699e62dc2b92f2d42a68d8df0dd2d47694b26443c7d81ba52a1e8d812aa984a9776e56752c295690b109525e43c8daa6b182fc599be38c608dd09736c22ee992aad82dcdd1c234cb506fa9654ced01173747092f46cb799f262b386dad225eb192ad69fac286e821e6d97d30470862c6d90f34a5d9ba528236834529b63847f9ba434950db8c28a5694e1077c5b9f667869a2e44c7f9ba5a8cd4e47f48683e27b5af6644dd0d56cb5b121a52d4694a506e96a3b44a88da964c852c991e2568a59a51e634c694ad8df29687838585634bda722ee2746d96b2d26b5898142a46d89921a0769ad132c28753f43352f1825a87e82fc648db3f4114990b706260b0a16e3f5992946b45496b625e501fea595b2d486a7234e50cb69fa25e3368d82b66e9910ea5a86521a2553906dc4c8f32b69c92f2d44516334a76852c7092a12f254ed3f58575430e4bc6150f54cad856ac619a1a14dc56da539a5f4e11e626443c7d9b69cb2a1672ee3b4799fa1b31fab39a627ccd98913616a0d09851ee6d8d326e3ec971c620d52cf310f15a7686f8e32decf836c7da1e8d9fa21e6447dada3325dcdcb12a982eeb19fe2dca992f22ea18b385a8ea9faa586f5675bc59d6d51d75)
(k 9 22 0x15b1623843842664c5536546b4f88791dd35a60816e3bc529923845aaa635ab18f30c51de2ce5acd31c625e2b4e14dc17e6f8629b69881dd6ece6b82694dca5e20b2c43ccb1a5ebf8356704db0df26e62bba0ae45dcd64c384698e318b3dc7bd1771436c588698df1b6628e10f32d5ad52cfd614c4ad20ad98b1b5c12627945a9a532a1be7750c9a5296868a59a90d28fd53d5f2de59cc8a72be83fd5f0df2ee2c4978f352c2fea9867abe1b934a62b0a6453918528e2ce2fe614cb8a72be59d4b2d66d891a867eaea1437341a6369a12bec28b509b8c5654c686d9773364dd854e46b41be758cf192e68b519a654beaeaac853c9987992f4fc1d64c49fb1266d4313f2fae2830456cdf1a63cc234eb17458858b7a9c98a14f152708c11c615f42c8b8a9a1e1be7d8b49e61ad21c589de2ce7246096934c1de54cd32d226653ca39922dc799d62d24cc9885a5ad51de5314fd0b48253143f45a8c111a4e50d69427e645c52720d6ad22d54f14f16a64d332b62b634c919b93226b5393f585015451a86628718ef1ee1872ce45d5f2a64bd4303adc535aaf93130e1e63ad2351cfd5d414325e608790f62c5d51c22d42c411721e6d8699e62e98a324fd34a35a3cc588c921a775753356d15f14f714d2854c1ee53d854dc7141ee6d9171c2c2a960daa39fab482d4d30b51d66299f5641892a666d432fe5ac1d56244f8ba2353931438485826c54d0f36cb385599a629fa0cd3145489ca1ad282d4fd0fd4e49fb0ab69ba09f92f2d47e8a394325e56c624d692f4fc1ac3d87908a1d51b7144fc548fd25ed285196729e17e9f92f61421a8787892350c72cde9ad51c97aeab68a595f0c597f2863acaf97d314754e89ed15f0eb19a3146d14ae692a7942eeff9d36642eea5a1a0d294654cbf97719e3fc698999de57d4b61575564ed)
)
)
)
(br 213
(br 154
(br 156
(k 7 17 0xa58ba8e30da3dc7799e17627ca50df30c09f1a63f99d6341e8a90da7095a2543ec9d17d14a8682646191716e7183665686d2da678d3384b50ff0d337c5a8e31de5c8564f0b3a1be1f679a1a30a33cafada1e637c77afa628614df0df34c7782dc87a46294e11172d4fd)
(br 161
(k 6 12 0x5bc588e33c4c38b395f22e1be618c552c314fb0ceabe29658d3114b64cc90c90ff22ea58b308b8b337cf13b452c27c6851757ca983bcc31da3cc8ba6264c599a60c31e65995f38445c7b87b8ff5bd23)
(br 121
(k 7 16 0x1791172d43fc8bb3e33a5d45aace19d24a70c67c63869a169b93d5656f1fa6349997b0858c756433e315171373bcbf8cf17f1be7b8cfacea597b57433e304df1ee3fc1e230ccf1a661c33c6fb3e31c7eaba19f1fa30cc9ababa97b2663863f49e88d5bd470699332baa3ada37e0cf1bea5878b0eb385d4b78cf2baa598751c5d4bc8973bc67c6785e4c119e6f55d4dd53)
(k 9 24 0x342879a31e230c6e49bac63ecae83424bb4e19e9b8f752d590acac652c61abe2baa384c4b1ada35e29633cd48f12fa628b314b3b55d62462451ccd98d3123b55d18952d93028c36b3a304bc9315743ecc3ada04e8786384f99e54c27cc315221e61454ccf1ad0e29899215328e648cf07330cc12b443c3d86149b98a6455327a19d6155943464466ca9b0a684c3845ccb95f18659d4b15f30e59d5343c30aa994767ced5d445c7b8c29232ee64c9b94b00c30da528ed43d8536c7d4bb9c630e30ebc97731677814ac2992166769be2ce372c2b221da38d230529be9baeaa9869cc28bcace5dd0f1be4dc36c2f23d8c91c27b93717545c6cc769bea5ac61fd5e45fcba9de2ea8b8769be0dcbfa3bcf1af237d5326eaf859cafbca3bd7d0df2163849195f0bf9ee57c30cdf1361becf860a6e15abea96ae863899bc637c634b3b2617778c6f8919772626a5935743c64c46f977574bd9332c65bd7f08b352c4a9e0ce9b632657ced3043bd771674c547030a648e31b63b4bba1e42d532fe32654cbba8e5ec52c2ee8798954d6f0d393743c1ee4393752cbfac61ee3846d8e32163ed5d4f4fd14b1e214631452ca50b511a294f133c5b90b0c121e2c62cc609fe28e618878fb42cdf12314a2ce57c3dd471bd2466187895f0ff30c9193a43428e4f4c329e564a51591a648d0b304294b90fb0c152c8798a6d8628c70ae95a4345a856862aba2548698d1faa78574f726ea594727a5880a32b47f33a434cf05a99e6293d1ec33c4a8b32464f4c338525)
)
)
)
(br 146
(br 112
(k 9 21 0x6942ee11a225993343d2fab4a1759d019afa91aceb820628b31642cc953345ab5a095382668fa0c5704598cd0ef4dc19f4ddc1186638950bb895166668c990f24630cc76b46d1910ba0b79de9b8da51dbd30a1ad28e3695a2be3c235a6756f4dcde94f079a6e21ebba96868c28a397b2c65dcc295b48c624bb95b2ce34d8712327eaf891a9e1ee36657d5907988a2b2669e51fa1627949533ad68cf8a39fa19e58cbb95f28e714cd7d5371372ce17f51c779971ad5dd9f1ee3f54b57407f31456aba1deb78c8b3e2ba4dc5a8f70c33f4e1a960c71de52c6d4cc19316ae099133a368cf8a92f61c930c9b8b13f456c4dceb18e62abaa3afa07b93726650ccd0b32b5ad30a1c533a255f51234fcad94b57579050c6db5a2941de369f50918df6b436895675591e119d5647bb8a0d6aeed086d7341b454b7a2b250d9533435a368a92b45b8ad90f30657ca19fa6343f4368de952bea721a10daa795d18756c19a2d45bcb111a6fcc4a7e2664e55b57c4fcb18918bf2bea78afabac18ad8753321233345691a2462cc48d5d2c54715b5f56d15d12a36c5486d17628e6181e63fc372fc159294d697d3cc8598e07f10e598bb18e2dc8306d12a31da13169b856d4710b4dc3f4c716e3dcd30798b32ee2954727e17e3ed370ae9e636cf752d3d)
(br 102
(k 8 16 0x15f1e218a4bcdb1ecbb86da1615f06fab2ce856d5f5b43bca597b12357cc18564cf326a3879a7e56d5d7141445683c44fcdf13f3bc28a6e0510df3f4db1de4b8598df2be5dc57c87923564c71b43c433c7f842ccf31cc38798df0a66d8da2e827e33cef1592ee314679392da7984dd3f0fe6f8da22b5a15f36c7fa1a654b104fcf32be6f96d1e227e778ae9621e63dc7799e033c590da788df5b49e9693fc19e5dca38a397e42c458ff26e2c4ef06f9a63fcf75641a67990f1fe9191a2be50c5dc1de9b92f0df50c6dab2ce8a1af212e63539087ab24dc7f9774f40a58da36c9190f18eacb3a6547e89b8f32969eb3208d0fece89b94b4f5e90fd2be1fe30c36c61b32778f12546745f94b0f6296618b499536c67539434a5)
(k 9 20 0x3685518621a22c3691a2be09d272be8b728e21a614a53cc50d0b37c30c30cd33ac186518a904699e30c5a428c9b88333c3428798651c8b16e1fe0da589432166385b99327e778a937c31c548575372da4e4a18528a92fc9f85893f286b4830c8b1de2a54b37cf3051cae9e62dd3701747b0519635648d25e9b99e30c2c6678c33ec879d614715f2ba4e53f3ec5744a94f2b2435690b495b1866f94f19f4fc5a52f1473bc28c5499ea5865cb3a964fd0f36c18656cdb1de51c30cf304dca78da43443962678879d61d61162e4cf16230c33c872344dd0b34cc5045b2658c4c8272be98d1b4c294a1862fc5195a1de7b8a917d4342fc5647b88721e7f8b199e10f12e1b54b30cdf1f12be0ea1dea592351c5b48789914a7b848c878ea27251ca530c2963069e9fa435ad14710f4f52f0aca9e4f4aea166d82b26284e2a486815a778eb51c3bd5930c9187e96e10f1d4db0df15a859a66086290d0cf1622dc878f72166996a1360ad93d2ba36a8e07f0a3314c73fcc289d2c415d31c439692b4778a19472c451ca18eb3140da21c518eb51c8d30c614a50ad86285d51ca7ada0a91463d8b15743e807a439164685f5b930a5299e0f31625d54714711a568a38751472b44698648cd316927a06d25c7b9626242e8a536cf1)
)
)
(br 158
(k 9 18 0x2dcdd4e4a58fd16951cc485f48b95926ebd84e4b5372bb85a8c117d6247eade5b44e47e8c158c43d4b6641391fa26e31d891b61c26257d56ca18be94b286b194a8683a97d08a624a9058cfd2722c9670879a1334638bf1a121e648fb0669fa2dc7d9b6868d98ed28e1c22dd390dd2724c866486ab6c48f12d5952ba2ba624139684419c234cfd21e3241b67e99d25e1fa4bd373346e4ed050d6f3f4dd1e21a7312a394b2b637669ca19394fc7f96307991756ca3878ade2dc7f84e4e158caca6e0dd1da6b559312f68c59a916332a7e9396e5a507f947114374ac9da0b758c9c9891e2ca96a4a86e8dc86189d684e119f17e698f1052a363f443d3956c9f89cade58c3743aaba085bda1e670afe1da2559d0d29c22c61fe30d772f66e90d4e45ed1b5642ba7eb2a21e36c7887699d12a2649c8c11373da5aab21c23b478aee9781dab195d1b335a3b41daa5825cdb43d6f2da575a73f452c3b4372b39872da34cfd43c1bea590f45d1b0cf86e8d343cc3ace26eb1873cdb5bd390304769b63dd0f1e297aa6c287e8cd19206f9a643cc486450f3f55b2da2ee5f5631b33366449b98954c58d4305ab1250c69a96cc83243f4c4aa6878ad8ff5bc1a636d0f59c5dc4dd5358c7d943177172a58a19da1c352cb1afa8686994b02aa1e67c14a5c88786e46d37c758ad324644ed3f466d6d54d850fa8b10a597f1d4c93f4568f119a1fa3c4ed57575)
(br 174
(k 8 20 0x788dd0bfb8a868a79372ee5fcac86eb3a1da7e83ad3f2f627ec194f2a657c4fd8914b5f43ac30c7519e324dd064cf12be3754718954c33e798705472bebfa9633e9f9da22e28e638619531923ac9f97b3b51b0be97945cbf83bcdb22ea7854cc90698df3cd7d16e9b861c608ba29e368750c31b63bc79a961e75b4c599d60c30c0f63acdf3cc5f9173facf8e695b33ae88798991862c47104c9e62dccea6ea3865c639b65f5311da7eb8a628a39792f65a41d62a627cc751c5b86ea2e3bc9b8ed3f43b46eb0a16e4fc5f8acb0a8d92a13f4c40c51327ea8e18a3b47790b4fd9d07ea8e2658965438ae89e530a7d43c4f29bd15f246b699d19f2543ec798eb1ee0bf8bf18e918649a9684ad9b63b417e27c63a4657cbe9d6cf8af95b37c162684fb26c5f5373f5472b22be3f4bea1a4c43bc86856cd791b1f63bc7b97f26c37cbe8e34dc54c168ed614fd52d75)
(k 9 22 0xce856dc1316369392622be09793f312af8c4a9e529ad08b90f25e58cfd2b64cc9b93f33aca84dc97b3a2d57d5a4e28669bd062a7e0e120c26e3ed9d3146da5e27ec99531692f658d4317b4e59531a1cd272628ad2d55943417f58c1f137e6552f35a35aa5ad20eb3153f674325c55649882e9821172eea5875a6e9c8314588e10629be3843686390f36c3845b8c913136c43d2364c52c18e30c1929b88716e31cc50ca6f8a59b697b8a32e59c9885b8db4bdbb08794b0c7324db1d629670a36b4aa6058c22e6aee7eb0a1be4ccb189790f16721e6fa962be4bc79ab619a254588668c595b32a629b62bed0850cc50fa2b42a8b52ce5b859d33386be856cdb2fa3aa7210d35a4d8b530a2ce56d4714b3cc37c778f350cfd1ad2fa4e4a186f4a58eb286628c973429662937615595d42d256d472a637a0eab483134230498866a860f70fea19472d5ad0c92a44e43ad432a64fc2c4b52fa868192b49316b45486488d2fa86b4a0918da43c75051da126248d5f2c60c5182af92328ea98b56b415348c7538a5481d63fd5f50c21e9992354d0d5d42467e87ea6653d855b450cc499d08a0b391750d5316e4cc9b93f33aca8c103dc9b8df3f54b1a551ccaafa1cb15a46ca79fac282c65ec7f87d9372dc51a72c297d0cb852a72c2895674ca85a4e2b2aa1ab20db26250c6686696ad68a99520c34e43dd432a64fd0d06696a2a486b4a6156d37433a3cd852862fa52c8783359d14b15b57cc51b433aa592a316a98e99cd50c69d7905a90f52d0d05a933177266778d352d855d41e4468fd35a4340b560ce4a8e43416ac4a7e6b5c5143075b32a3aea3363c5855b4664c29474c4ed)
)
)
)
)
(br 227
(br 154
(k 9 21 0x1724c47d8609171debbabe18634c70ca18ff0c13ee718df0fd1fe36c7b4ed2e55f1772263dc8bac60d31beaf86d95f1beb19f6a587886755f4cc2ce1e6718df3862d57f1f6a5a8e0ed37a43467aee64c1563cc648dc8de9922c4db3f4628718db18a4dd0d0f33b585352a980d3234678c731487b3a38a5a819e2fcc119d192799a619e1751f56749f216234c11666f82a8674c9372ba9c61c65a869813e638c15d44e9be6285985dcb38da4f8272598f31fcb5384ad0cf29e54c2746995352cb185bc7987b2862dd9d0ce8da0da87879baa274ad0c295aba99205898e6794b2ee5ec33a3694a628b54343669c89c9f53047989d21a133139384ad674c88f16341bebf96b28617f2de5dc79a96ce8a99431be43d753b5591b93060e32d54b1770315a933c6098753ccb98b07dacece9914e57d02f64690b0c9b123269c8858ff4950f19b30e1ee469e26082dede963342be99e1da36c7996348d4f060a4a69c679232d622e262b7933246a193957c3cc7d94307ba869195f21ea984c57d34257c99a8eb68494a181beb59bf3047090f1e25dd6f564ba89b83262de608ed0c358cdb0c12ee71a1e4dcfd2863cd5315351c1ee43d771be36c1be38c6d982162c981e1775e32ea684fd24abb8bbafab380f630cdb1ee51c9b8e11a67eaa6a5a7a1e228e3bced09ea6e568ba9ee06d0ca31c2aa623bc5486190b304598cc9c229657c678a5af663433d0f3b43425ecc10a5b3a624878cf3b48d0e12091e25acc49da4e8a78bda8e43ca58df97529e9898a6f82acbd91a0b3564e108799e304c503a9823c49d49424a674e093d0e316b36c7693d784c11621be10f28e718df30c1944a9da5c81d459342224e10569770ca6746d27a0db4f4ce9826482b5c12626a57d3f55d)
(br 146
(br 112
(k 9 23 0x2be30ea783de7541664687f4e4a194b3342664e4cd3143e8518668d3234951bf2ee38ac89a56659d12319311a7559d654704fa9c534a655bd01b44dcb30babb8598db18e30d230b7869abe48d390919869b99e66b5a6140b324633dad1b4ad0b393728e1be28cc7052cb551c9b8c77046d5f42463cd370bd90f146538bf26e5dd4b28635a5f4a1ac686ab20668539762d46f8c74fd5f15f0c3a7e91a9e051985714c196706d2353910f146998afa7ead97d0e093f57c46d7d13f1d63dc6da462facca8eb685dcc59c32c631c4a95f7d4be99f0eb2ee2cc19e5ddf54dc33e5ecbf8cf3dc30ceb48caf8bd8fd18abea8e246ad8af923048ccd3e2fa8ac9f55f42b6be9232be34de530a9b97f53c674d08564619a75fcc195f715048bb9a12bed685eccf95a1471b67598a3f57d52c6cc5acafb8a8245ddad3ea9faba11b0fe5ed592b657456c5a8a50c3334950ad8575477d48d32a5482de79ab21fad098e36c19a679872b66980b1a6ead9477046d0b56b57d04a94a6b456d7d17d2a45f4db52d3d)
(br 102
(k 8 17 0x2b26f87d5a44531a5b408a6d8c31471faadaba079a46b68e68b95740cf704918daac85b46d15d1fc438798f222b5a1b63dc7fa1a6545745b4679de4f47b8f30f12be1e2779693fc42c7f8a39372cc12f2fcc316225e7dccf3bc7bab21393cc878ff48c8d14f0a793eac9470a31692ba26e50d9535a35a46ab251cdf12321e1faa5843c7eabe5ad392ea2ba3cd6932a6d851dad11a5a436c46aba788ba14357ca585bd37296ac8bb8b7b22cc9950c3236154e68bb1823fc1593059d0f66d92a15f32a4a9fa1e62ac618a599536c3cc3f95f33d0d026e52c6d565c132a15937d0d1953f5bd050cdf57cb1b1a19932a434df4e43724e5991faba842d590a59364f83f50f36c43c954f4a5)
(k 9 21 0x21c6184a95b23414aa5814ab4a964f4a183d8a553c5b9473cc4f50b37c2a4638c31a675852c9f8b48152afada5753f0a54bca39f612e3ec5293f43cdb0c728e56451c53c9fa6e43cdf3fc14f43c9bab6574bba162b252c5f8db027c7b37c1f66d9462556918e5dc18e37c86ad29f87d82fa36ad21691b5592ea6f94a798ae84bcc31b62556906199937ca52ee778234c314a2dc7f830d4b25e5d49c96d21e6d9d612e21c2a421c6d94626e146439e62e88694a15a4c826c4b8c72c62e46d21a1e6528991fc1de3cc6f90f28c4f91a6787d851c4f8c73cc87ab63bc11a1fd3707f2726f8ef1b613e21c468ef51ccf0574c31e6a38db3acd33144344c8a50c314a77851c5ed591ee598a515950c2b4059a6e59c5b91a4e8d621c564afa1e4345298609e9868795b14a2fd0b0c3326679be0ef0a913e3accf51c918b72166987792325e42c48c8796912a5749e9fa2d20e2518b931428642d3d0b1a5e42c7d09527a5f4ba9fa0ce92ab4a1a5289e8950953f4629326d9820be90e2e8a5033c7598a799a65a827a56cb495a6184f45a45995a6191a08d3ac7996931451cb10c715251cb48ba0eb18e9f8c289d5a4ba85b55b4f4ff14a07f15b0da2eada5a4588b495d05190e2e98a234614a533c27a5aca38ba11a1de569860b12eaa399e48c4a9a627a04b8f2618f717e588a536cf1)
)
)
(br 158
(br 186
(k 7 13 0x12a2ba304588ea6541c6a38b71fe5a8608b51e256837c7984512a50cc916a8682d44521a21e3f443c452966499a14734c7187514737c7f82d46d0b511434ca9a1a52c36d5d43c50c6990f0a92865a9e217e3fc3f50f1a61a67892a76834c3b51b56cb186fa96be858c34e224db1da37d0f0db1d67d9470db22e37d4b3f4164b71630aa2d46688950ca5)
(k 9 19 0xdf03048d98e2dd6b35a16b304ed06d2740f131d6b11b6b443ced2b5ed21a07f98730c1fe6195a30461cb73753901848d1da7e9ed3124e42b2bd8fd2721893b47e94328eb794b2c6cc83054732258c7689c9ed1daacb5a07fab6186b191a6b476a1a0db2d660827eac9632a6d6a721c213e6e8b1b225a405b963174dd0db644b7aa6d69f53f41fe3cc978b71c2ce8fd3b58525411b30e5f55b079af69f9471891823f4a3ade50c5f54b1391da33436cc11fab1b322d61fa1be3853721ead83f4a19395dd4b434384cd843d1b61c2d24dcfd216b58674e1034a4a96e38539374768c1216ac843c8b88792f58c1ee6dade1f6758b791725c9b9fa26e4c831c45cfd0c726e708ad3746f4b94e416e3b47190b61ccd982a981b630c609fab3869cfd32eb780da3ac60b42264fd5dc6fa96c294a25e5b4768d31ba054d6b2b2f18769e28549790d614174d292a6082d61da97bc63c5ed2b478c16333d373748787d85ba2e3fc33e9b9b9385591c110f14a6dc4c9baad94b17214a608ad8228639c225460ab25f4a5b4a9c8529ad16e3b414ab589b92f35a58c2dd0f1e35bd531da1daa5b0a7e86bc7449939a106548114834355b624b507d5392366e96b0993b42645f431dad16476810f56c97a723055906e8c11faeead627e52ced6143f50d076aa652c3f47694b694a92d45ec5656f2962723f5630c49823f4a5a1a39630c8d90b09c9ba4346499d1da30559086b7266d530ed2de58c5aa96c294af286b4953da17d37486a7216a4dca396d3f426ebb90cad2ce823664cdd078bda36e9c8fd2d5dd03c497aeece8fd0fd2d4ed15325e4e4d097742a3ab0aea87e86e8879faad9430c496b61c7992f19e3c4a38c4a1ea995909f89793f2f64aab650c615596743ec4dd6b02b4e11be7e90f1fe0e11be419a1334698db56ca185bc7d906734be843cbd9066846d97d335594e41f66149557595)
)
(br 174
(k 8 19 0x5a53f2a6b594b15327e8d8af9533ea2a667dc52d67686e8b91da86830cb4a8e4fcaf898a2616e51c6d8ed0db4fd890cf969226a393127eb58714759b62a46380cf51d7d30e52c7793f7544fc67a1e17d38a57d475ec43c9f9d676a360ed0879d536c76b3ea786b4be875936648758ba0eb132ea99d3b454cdb52cb583bde70fb7445f4618ad0fe3ecdf0dd0b2f28c951c3245b9d10ea6242d6648b77148599d4dcfd0afa964fc1be3c88b93f374aca3613f374ee9532623b56b0df2964dc36ceb1da7eb0a6289f86703bca37547590f3b4b58338549ad1a721c750ba3b4b19373f41fa27eb59b660843c9fa362dc1de4c8518b722e3bc98b3a768b48ed3f5852542d632662a7e4c40fe2a4c49ba5f4b4a8e0dd0c5132ce8f751c989faca821e324bea96624df1cd0c91b67d8b397f57c5f451ca9845d5b5f49b0c505ac2a9619d324bea6e4c4fd15f0c51fa1462be6fb0aa597d3b575)
(br 118
(k 7 19 0x29e65c57d3f02e45183521c1087b1740883aa3f45190e2e8c31c416a4bc66b8a3c98a549ad05ab8a6750d10d1323f419a1e445675a5097aa62a6998b5a7ec28878ef0f150c2be56ceb37aa3aeab6857dcd32a27e0da62895286654b7b3a17d67429643cafb3a6b49517735e17f52c99b3a54d9914319e56cdebe208af2828c87a9686816abf95352d855d559)
(br 110
(k 7 14 0xaf97733a067abe5acc8a9ee28ceb4a0ce97f1beafa96654b587e93f1c219d2a67e96b614098ade45c9b9fa28c87aa6caa1a16a694ca8d294b4357d5a40da174528756145ad950e2b2aa1818a678ff19126e30cbd96e28d852fa9cab214f0e4983624e2a865ac16e2e88d4e411a37dd5304c514328e2a4868639470a9a1e51c8b9b628651caf95359c21e45cdb1be6698a7e833451cb56b45485aa1ad285fc5a9f53f49c93f6156d)
(k 9 20 0x25e25e4dd53079a2e192b792f50c53c1af53ca599d316e093139a368b534a1c16244dccb96725ea587e866879432ce96b312d28d296a868af94b2ee674b38918868b7b9a794c8a9e16ab5b8a33ad2a726557d0c887133a624e09b9294d69951a55f58d0df2a61dd305ed0c116ad69950a58e17a59d0af8cbb726b5531be36e694d7ad60ef5ac644cf83bc709929796b54d3715310f1ee2a65284bc52a9e629b630d3104bd976e4d2864b3a3a6e2865d2f11764d5335aa59fac280da7092f2b42861857b4ad154368798df0f329650d9d0bb38a094ad384a50ad28666850c9fb3a334951371cd0bfaf6a5b0a5bc1bf25e6b5375a425e5ad6965428d3f286ce8c996f0b49932de6f8b499f2de79b3abe98a09f1b63265dcdeafa26ec286d8f334cc54e40c534cf325e2dc7b8ad2d5591078890fb7155f10f322694648b5064abe59dad1672be2d57d52c43d5b32a0ad9ad7349519a2c415b7345d32a5f4c51cd2fa654754e416aaf81625c8de36d4b16e1be798878b556c26637d5f2fa1de36d4b14b3cd473f40df4dca99433243cc4b89b94b2866f98aacaea27250ca38a91c618e36c1d450cc95a431c2de6f85d0eaa39390e0ad2684609316b41d67d90f35a325d51b473451d7d66421e3ec758ba38a724c92a4c501c5305931d60a343d5b4e41faa7a664c435ab48c938aa98af8b51925a43adc550c324e2a7e62a1a0a9272be9c53222d24c5ad09f9c235a468b5435a51ad0685ad38a1f62e53157d432b638a1824c45ab5a1d547022e988eb57ca9a8643cada1aba860975067caf91b53dc5043c77aa62d533262d69fa4e45ad3f6156d)
)
)
)
)
)
)
(br 241
(br 3
(br 154
(br 118
(k 8 15 0x53c5ecdf1772ce255430c297e7e86d8c304f8db45c7188b89714e778ff1672f2564ae9be6081be625673cc53caf9fe3bd3105746196f3cd4714f29c3fc6d8aebd2b3859d8945ccf0ef2263fc67aeea58a394f1361e627c628e319e33e5ecac9b32c66f9430fa8b8a58548c137cff3c436c648e313e30c58c59ca9a7a5642bea9aea608645532be678a99661532c65dd4b2be2a652d5d29e7e96b43c52c574bc9b638c2ba59d4b3ccb58614ae9faa98bc96f50d23)
(br 112
(k 8 16 0x1392a616b2b434cb1a4a4e4a999e3f4494b58d31fabb88796f15d2ee6643dac62de7e8f30cf19f5747eb8a4cc2fa5689d2a65b47ea72fa8918564a58fe28c458518da5686f8f715a4349d15331418ebb84f4fd54ca52ac3dc7994313d2be21aac8a194b58c998638fa95a5f55d49414a48d4b2862eea39fa123296aeb8a18a34c638c32ee50c598cf4e41be51c879faa9b6616619113d2b29b8d32fa598a593933c9195a2ee2cd2515943426e3fd231592ba5993a2724cc9e87e8df52ca394a0df1b457410f4955d2faa58c707a6789d3159d04f27226e24aae9392cc95)
(k 9 19 0xa99634f4b69be38c8d13708597230ce30c13bc30c3e9be14b1f44f9b60b1a962f2918baafa6d89e9e63a9fa186254798ef05f9be296564919b61532c6a595f29e868a38f326e42c296bc97f27a42ca794736cfd304a50a5852d3d4340a352c751562fcdb3049d00c2418ff27c43caf91a26e619be3ca4dcac8df1ee778678551e627a619c61be42c37cff1ee26e31c919e63bc52c9e89ebd26794a0c313e7990b09f18631c5b50f37c752b42fc7185589530c77892895062699620cea7a60853ce327a2260be28c6d1ed2b24f4a395d5ac1364f8c35d4df06d0aa5d43d8609867983dce31de2623dcdf50cad0e326221e6d92a13d304304ad2742966087186188337c53cac9e65694a0b3a96052ac67b87f0f725c2466150f31d532862baa78cf97d51cdb2ee16218229653d8536cef19d2ea0ab33ea995f29e2c6c994a6f9fa6485283a8528b707f96e3cd3329627a564c338cc12d428c30aaf94b2fa43c52c30ca599e0c352caf863ab252b3a04587d9362b4b111a678798832a6528fe0a518e9b84e95d52c44d0f304df03c8df33cbb8510df3044b8ef34c28e28e7dafa2745f4ae84b9822ec22e4d8c328c99a9609714a6f9390c153ca5898aba879b66285f87f18222e25c33cc70f334c52c4b93113e1d469986628a50b10c1162294cf2d4f1)
)
)
(br 146
(br 112
(k 9 22 0x7d53f57c59d5b17752c02948d664cd0fa91ad282ee684cd34a46baa066bea46b8219a2e867c87afe7545184cc758a37d470459b9a468da03688d1144a99a3eb3a0cd674ccb2a0bf8da528bfb8a694cab7a034c6d8a721e3dc6b1869199ad69850d693728e314668da734ad0d339a1e634c7586d11ab79852f653c2de3ad372eea5a1aac83dd6726e53c0fb26e59cdf0c528c26e4e4bf2d42d45198e36ab20619d667d3729e868a95f419e2ec668c7156918878cf2be3925ad2325ea7891a8615f59cbe92356c19e53d7d2be56c3ad2351d6d075b5a19a255f50c53cabe8bb8b30cd19333e5dc75bea9b85ecbf2fe33c3cccd48c48d5f0cf1a65ec3acfd18abea8e56c48c0da684c2b921e631c7ebea9b88792a56d4f1c11a15e4aca250668cf51c8794f02b8b151d372bee28af96726ed6848c3ad7f51cbbb9a10d28e2b47bb163926cd6717726e59d5b0c33f57d52c52ce2862d5f4125b5ad07b0ea234d697773421e4dccd1d6255f54fd5d1a52c63265dcad8eb0e09ad1eeacade5ec1d6ac8ff58c3ad3f28e15aaea6e0b7a6e46d59644564b38a38fb21633c759634dcd315b14705ab829b8da326d6afa0ad92a5748d18529458cdb35a1371b57d52d3d)
(k 9 19 0xa914a28c1f45298e2cc5d8d30a511a2dca39866f9230b4986186699233ac20c518a904f9e642c7f8a394f21e2ba43c51a96678be9c121a19f18e79963186ac94a19d15931d371892ba6849ba96b49430b71fe2ed3f37c10e25cc30c325e3fca516e13751c58cad97e4bca599e2ee639d61e658c618a38b1a7e7d9a506f97f2b24bc9fb4e19d1de3f55d13aa3a9627e57466d4b43cdb10b0a32965a46f8469de36ccf0ac91a759a66282da2b45899e6296a13d43c9794716906190d29462a1e2fc9b9be2b253c9b9fe14b36cfb0978b495d3f43f4a536cf70ac87ea96294db3bc30c28e58c9fa462b28781d4f752cdb3ac1867e8ad08a42cd313d33c1d62dc918fb5747b93910d5a49e83fc6793d4dc2a48696e21c5f8f737c33c6f8f70962dcb59232b242cd3234c102349f28e274598bf3cc51c46827a2a98e7f98513a5883dcff2ac2867f93729608dab62ccad18a2c54730c634a50a91620bf146ae851ada15d1b4b131428e4596913e468c6985294cf0c11620758e2678ba0be2466195a254d313d2d20bf1b43f962294db3c415642cd68a399e6f834ccf1fe7883c53f2b648c60d6936c2463fd5965433c1e6ae9372be5b453c67d3728e7f87f90b564df0878f30ff23629c7b9162cccf3c427e33d471fe2eeac9de4684dccb82d29b8b3564c196b05c99ea3866cdb24633d3f575c51371de15937c788ac9deae91a1fe2da6745b53f246a38ae96d60c36d596b4ca90d2c42969e96902d23692e31ca393730c21e52d9958c3fc7e9666f852c9b9be48cf31ee25e27c7f95f19e2b2618a59b64e50d0a59473f4951e218231ca39332ea654ef294cd)
)
(br 158
(k 9 16 0x2ba1b48d88d8b4ad66b4c114b3b434cb58ed4341863fc5b86d8c32a68794b375390709f532e9c8644a59372ee26eb58ba7e99d0f13b42d68d8ac9632365acc11e935a50ca589bab69c81ba3854716e468609430dd56c8786e8c152c753f40ff56c69963234d6a1a0d31c6608e10718e151cfd1fe114cd0ada1e50ca394b2d62967e9893b5a52542543f4608f156c9c9430fd2864e54b1ad12a3055903dcb7ad63cded16b03e2d69c14dce1182aca723f42d69c931182a987e9771fea5b0a5a89c8c11373f43049c8fd34ea5856cb79ba3246696318226e254a39facc87eb821fa5fc2ee684fd3da304bf89f9776249cab622eb585dcfd1c2b1a1a0ad4dc8784186d0c91dace91b19f0b715a6e90b21a9c8c156411b33e7ea1e4dc60aa61672de7e8c105d86d3f57752d852941532b633c834dcbe8384798df4dcbe99a06da72ad96b2ce3ec1ac7d937186b19430e31b63847d985574fd0fd2ba5689b81be76a1e3fd5b1b650c7d879abac483ac87ab634cbe87d90f1da9f8ada7250c3f487abace8f165409532a2e837c3699243ca580f4eb2a4588ea7e81c4c91fa1a6304752b42548794b2fa668f10fd1fe2b64a86d8c11a61fa3346992a878a18d312a43cf10d35f4ed13710f56c3ed4315351c21e51cfd286a596a06d8f71c63b4ad88943c304fb28e1be36d4b3f4164b729575)
(br 174
(k 9 18 0x2fa565c53da6744fd8913721e54ca595f5fc54c9fad62fa15a5ec87b8a1592be51d4b27ece852cb92fa3c5891132a6bf8684ac9c13da6241de145472a632453b8aa5852dc55f4f319f2a64fd6b3b406b21d7f030c6f8cf11aa3867aee8d96b26e4fd9d0385470df5ac5b8b2c483a9d5304dd16921e2f27044d86e95b3247357d1b67154b0b48eb1a65f8dd09b36c13e45c618ce1b645c9b52c64c3f9533241f6bc9530df1b6375c567cb3a8e162152434c92166745ba6e16e36cb58ed2fa2fa7148b8ed1b6a58668dd09f34e3fa8ef29fa15a6741e6e2b9a5acb48564af96b326e28ea087b3657d3f24654c5dcafa96324ed0858ea3b426e59c3dcc11d47686faa6b58950e295334236d4b46cdd1cd12a2d6b482d1da7eb0a33a54ca588b95f21e39a2b6a3afa1a31723d9890c927c558ca14717495077a9648c8797f1d498833aa39927d5370bf97734ea59f52be38a614faa6ea99fa19e35eaf923043cd08a33159d1fa2bec2a963cabe9daba82d6628c31e65d4614c497554d371691372d2624918919da7996b4fd95)
(br 118
(k 7 13 0x9f9bd19b2fa57d8915f2fa7e867c5aa9e50cd68bf8c54fc1ac3d8750f28db8a1434347e81c445675a50af9bd2b648d4721a4bc48d435d453c4bc25ea798a7e8afaea4fd855b403698ac2895286654b7b3a2ee5fc5fceaa8e4cca19950d31cd3bd535d559)
(k 9 19 0x1370ada8e4dc6d34a2d5c50a92969c99526212f3aaa79772d659cb183e8c52961e4ceb4a654189262704a535aa794309b967674c48988bbb3a5acc4b4a2d57d16332259c9793126656c9b8ad15b4fc4bd9d6556914b0cfa96798eb16f71435a2feb78b119d38a5ed3f3cc4fd6b09fb3a71443c9b99a36d2f2a60b38c532eb4b3a71491a86ca837abe98a9c98d16aaca1a1593846989785d9c2528b50793143243dd4b2be5adc526213f3143143263ac6993f3155915f52d690e08b497752d593859d0e099d2d62a64bdb9174d698217752c9ba722a648c35acf9bb2d62be5ac0c96b5533361b646c6fad697a9e32657ccda96b486f8a791b25ea996b296989fac286b4e2abe1ee50c5f5672eea58bbab60e6b8a4a8cd11719e28c7997d32a6286d9952fa334b10db2fa3aa720c32ee1beb3a96172af95b0fb14b2fe3ecdb51c4ccb704a9ad30aa59231663ecf33f41944a828c6199f37c7987b0db3acc516a335595d43845b8a91c60c957c31c36c61a8eb495b19b37628e45dad0cd1b619287baa3687147d8eb174af83adc5324a93142a64bcb5856d392d650d9b13f1d627e56ce157c54cd68cbb12b484cc58cfd3ce25ee28c953d7d3150d056ca39c25a8af8a1ad26484e4a19be3ac6d89f9c22d50d6942a65fc75051d2332487859d472a643cc516ad682e85fc5199237c752a40eb57d43087a664bd534357505a9825d418a53dc50b185aa6669d533364c5ad3f4694c89234e45ad3f6156d14f0608fd53cb39373145a87b8afa962dc6d96b03f553286675951822fe54cb58c36150d0b534a654694a5a1abead2057cf6ab66f8b7392c297d0af9392d6c289567465cbd95365438acaa86ac82b69c96b27e11a54ce2a86628708b70879692fa51c8b9b60f62accd314fd05aa1ad283f5532be4fd855b4dd)
)
)
)
)
)
(br 154
(k 9 22 0x5598610b1fcc7077879a461fc5991a698c693d11a1ee2fc3dd4b37c14b2c633c71a7a5283cc619be45c7f8e32350d0a590d30c558b707ba4a6d92318e4e853ca38a5aa69b88b87ba861171864794f13e2fd4b2fa2a65aca7a1e6d8574a989d52c698c73bc48c7b8b70f718e43c711664dc859c67e98213953cae87f8559be34c51cb398633e67a9619e0cf1743a9be0e3174c70cf25c7b8ef43c2ce2fccb97718e3dce348cad0858ab0fa1fcdf0188da42ce32c4674b193338a26e43d7512315f29e51ca58a7aba33a2acb5a6213e4b83dd4b2c6528ba86d18e43cc137c2966f90b1de26252cf7246a18cd8778f752c3dc77a667995a18e0c313ea597d07b89732e31d5328653d230cfaa653d8536cbb8588c29b677829455a9658cae9be7e99210f38c2644f8750fe14f43c69937296719825a85f8a307987f33c6089b91726c4b9a614b1b46397d21e15f15f52ccf0ac8c71b48794ace82c413e22cb11324d91333c30a588bf2947f0bf22613a574bda9629e879826f853d7d0fb0cf45c5754752c54ca7867aba879b6628618db246304528c71a60f337c58845d4b11a678ac89f2f6618a531419e7989e94f494a18952d4f11631fa2743146d8ab16e2fc43c9c97d2be6383f4ab5dc27cbe89b8ef1beac8b7ac612552c9cabe50cbb0929b31acb529422c63863a6e1e63f42a4a795d2fc2ecdb13730d7f1432baca8fb03dd793f42dcad54d2309c91726eac89b9232de4e55309995a4dd472cc15d53ca394b1476cd251b3296e28a38518ad0fa2954b67417d2b5f517d52c0e256aa65b53933ce114713267445c7fb3618929eb38ff1de0f31de1e667b266bc7e87e9674c54705ecba9be36cc119e8b8698c31c2bb8618df1de1828ba86a58ae96f1892fe59d4b18953c6446449716ea9859caea960b96455329e7e96b43c4c430c52ccf17b1fa989be16329698a86af8a98a994f1c67e82eac4a967994348ced)
(br 146
(br 112
(k 9 22 0xf09a557c6ecc195f56c5dd4b056ca58b32460ef2346397f16b28d99334754d28c999a62826e878c71e628ccd2540da2344a99a3eb3a1d5674ccb2a0590bae08a334a655bd043c7b8c71e69199ad69851ad39a5681862356f4dce58ad29e3c25dd4b435591632be53c0ef4dc59cc8a0551c4dca38a331c6d061a6e86ab2be86287596b19e0cf64c7e8eb18a9b85ecbf19e3ad232be0a6bea8e56c1d6918952b62b23347b95b4dd4f0df97f35ea390f29e1d6565372be2b257c9bb5a12319e3ad12a8e5648d2ee07b9d658c439bb5fcaf9777341bebd8eb1ee3f57d52c3e2b595f3063e2734c1b5a1d46347590f26e5ac8d20b35b0486d94716e31c75bea9faba0234678a32d6878cba469cab64bcae831c6d8438c756c91b726941fe9192f2ce60c99abe16757cfb4fc57c3fd2318ea1819eb395b5f4ae95f0c71f63ad2351d6d0c319e694b19670a935a4fcc48ac98651caea6e06194719a9b91b5659116715928e33c759634dcd302c69bb823694735abe85748d1852c65287e95d2c66d84dca38da6b57d52d3d)
(k 9 19 0x9714b15b16e51c434a53cc4f4a1a166f8618d33ac14a3688d1520c34dc8d90b1fe43c43c4dc28d4752ccf19921a21626eadab215aba8fd29409f18eaca6e09f3cc67a9650d690439e63fd3f37c0bf2b6a3986152798b708b1526786798e7584fca39392b27d8a793f2ba878ac81759d2b24bcada8e5a54b36c13752cb58de95d51ccf0a398636c878c73acd3314264528529de0dc9fa3acf718a1fa87887a460970c24a84513d1231f66390f1b45a50d29428e368951473f4629326d8264c316e33c296564ef234859a621628e4bc9b90b2743fc5698a26e33c4bc9e9592dc30c7d8ff51c8d036d4b18e43c9b8bf1b44f58521a529be6086284f82e99e294eb2d40ea234598bb1824f8638bf0c73fcc289d2c418e3dcff2ac3fca194b051ab63ac628b695b23458a8e6183694a15f29eb69691622961471d62eaba5b4c515d2da468be985294cf14b1823ac52d6912328e2d248cc32b44a9a61de1de588a910e294db3c436c5b43c4798ff1bece8b695d1ee1ac9b956079a6e51cdf56c9f15f03d51cacb5a2d29785a4df1e64dd0b0798ff565950ac94b31a5b41be3c5472b653c6d87b93719e57d4b575c51470a39b69186754729e4e4cf6b42466da1a654b116d25e4e4ef0a7a1e1592d2ce98d08b13eaf860caca1e52d9937c26e63452c4bb326f9e61fa7b8ca95f0bd9433cd5914f36c9ca1a043a1e25c639233f46292a3c4654ef29433c152b38548b32ba9b87fa8e6f821c8b1a67884dcc314733c3cc5da7e294ef234cd)
)
(br 158
(k 9 21 0x5a45acdf0b3bda5dd1b19b11752cb59da1da86836c7f8b73753902dcd99c235abda722f6608878c110f26e5b9770bf5acfa9fa1322dc978fd3b40b49636b5af26e234bf96b30456cb5b1216b7a458dad2861c2ad94b4e40c1172a398d5a452d632b67e81d6ad963234d6a1a0f31c6608385473f47f8453342b22dd0f28651cb589929658c52cfd31276b4a4a89c8b19fe2b6b583f55b2c6768b70879171fe254254e14e460ab216e25e66c30476ad6f6834c708c1564322a99672c64dcb71375ad3910f26e56ca58ed3f5852d43b47e87e87ea6e3fc8785556ca589f84dd7b56ca19471395f4674608fd5bc182c493922e5dd4b0c19fa2ee9c8c158d990992723047eb821fa5fc384224fd2fe4e43469bb12ad94313f5ac2627e8e5a72b1a1a03965b8e14e4569ba4346499d1823b5590324fd2368787ea6e305530fd16a3041321b4fd5dd4b614a50b797b2fa2de5f4cd4e43f44397722e20d36e5a8fd0c31be3f4cd4dc648dd2fa3c55b1af3126e47e97d59ca182e45ad374e4788fb54c2fe6441b687ab650cfd0fd72c56ac606d8fb30a7e92aaeb2a0d19953f4b68654c914a36db943c7d9891894dc0e33f459d6d43cbe8f156c0d31be648ed1b67e9a510f66cc197d026ced1a6cc8fd6254b16718930645d4b50c1d41da788fb26e1a6a5b321e23eca5baaa3852c5c9f532a2c40df4dc878ea649fa3ba7d4ad1e21a65b47e99a19b1e28787e8f152ced57575)
(br 174
(k 9 20 0x7345fcad2fae284dcafb8ace8be8db62413f2e45d3044fc608db5ac236a393f17737e67cd79a722e7b4c48186799891823c547192e291b52c19e759892fe5ad5f1c50d78f3b52e2a8e5dd7d08b97752cbf96b43ced0859371da1b727ebf94f0c74ddc537c38a264678fb1363054f46cdd1532fa5a4878bb8bb8dd45ce2a962d237419d37cfb22e182778778b717e7588b8f331de70bf19a52c3ec9f1fd47034e368dd3122fae291752cd6b82675370c99af2b69b8ed06ea2e7145f48ba6ea58b48eb1ba1da3fa8ef29fa22e064a6e3a94b37c5dc9fa3615a54c628a59533ccb58778b725465dc50ac9e26086e9f5262ce9da054db32be2a679afee289b93f5ac52c798ed67460a1a1a636c385690db2966282d1da7eb0a33a54c192afa961c50db1db14677547735048ba18a30464b5a0e6b5a7157f2be43c750757d437cad94b2be59d7d26217d19d51cc93ea9b85dcbf9a334ea59f52be38a614faa6ea99fa2be48c3323c4dea8e59c3ac518fd67457d8552c7957d3b57519d2ea3cc159615373c22b665d6954c2d2624918751da7996b4fd95)
(k 9 19 0x36c61a8ee09cd1b4d28b571466452a72654988a79672c618a52c3c99d694ca850c3054f294d68978df29626219f4dcbbb3a5acc4b4a2d57d045c87b6628697aa61976ccb1967624ad93715b4fc25e62b3acaad20d99e657d4b16f7140eb30ccf8b399750c67c75a7ece89f92f1c243c629532b59510f12a0df5f4c54e42958d16aaca1a25e25e528d39c22d4628568c32be5adc526212f57c4fc758f313f296b498a08b8c315aaca9670b3a09b98a2e96b3042eea59374e452ca795b34a1d635aa999b0df5ac06fb8acf9bb32ea995b2d69b8c988b8df112af99b52d690978df18aa995f296989fac283ac5acfd57c918f10b1aee3dc5f4c495f0fd37c7f8cf59d4b17719ead859d4b1725fc7da8e1cd0aa4a8cd16232e4dcca97d3145fccb8f322e4dc754e421ea593715b1f63cc3d85b8db3acc516a1be50ccd5657512f1d62a48693f15f2d213931c1f634dc551c0fb36c798c951c754c722ed68da2fa57d9907d8eb174af8b19925481c56244b85553c28d5327ecb81faeaa9e50c9f98e097b266f54f2a64fda714f15b1c2afa2e8698a13a2643a8b495b2865a89f8c911a3047e93916a86b4a09194754cbf8ea21e1d6af8989632a643cc516ad682e8752a40eb57d4313325ea9a1aba86097506288da9ee282665a9a754ccd9316b4fd15b4e49fb0ab6853cceb4a29e4dcc516329e1143f4ce93765460854ccd9952d67eb0a2ce8d8a78a5a1a46d7d5a41b3052986bda72c297d09f94b272c28956741a69bb2a1c56554356405ba1e45cfd2d427e54ca1b4e2fe63917069d4f28e6d9170ab334fd3156d37465415a37462b0a654b7b3a2ee34ebf8519d551c998a5a8665428ed69b354d750c4857d7518aa9a6631212e6285496e614b3a7e22e59d430eb0a995f2a4ad93f3149186551d6d10d34a18aa183f491aa6c29474c4ed)
)
)
)
)
)
(br 154
(br 112
(k 7 11 0x3f431c86a4a18e23c5694717d3bca50c31a11b6ae82b47f87d12a928f351c4dc639472dea996614f3f4a18f315a15a57443c9b986bf8fb05b8f75e4a793707baba6394305b8f71b6878c74e55348c28e14b674c50fa2b55d0368b15fd6307790f28c6383d18d36643cad10f18e5281e8c32d525043c518e21743695a18e6281b4ad2da30cb54e4cf)
(k 9 21 0x26642d1716f13d42d370ad51cc107f2be51c10b186ae98e1feb18859a64cc4e4c58ff1372b261a1e0ff2fd4b304e30878ab0fe719f615329605f54c2290d15a699e63fcf714f0f3123296a19c63f4c908597e2a64f93131410f216c498227c52c619fa192062afa5b48d13e30c568c93045e4588c5192989a6778858b10c130c3044b9a6494f111316308d0ae94729e469e650c519a68b8b70304a19a6a58973bc1a630cfd06994f3f4870a79fa8b8970b32dc77a1e29657c879fe7684cc5f49e94a608a91721e62c654ca789d30458a1a1836bc294d7b0a13e559470cdbfa2aca7854c4c47b2ba7b94f0baade574ef04faba5bcb3a8e2fc574ba93d2de58cc2a2ea58bc94f2865d4574ba8ab29ea9a460ca5d57d3041c43d91712e614b13f41827784b92345c5b830d4b29e54cb58b943ced09d08798276814a4c48722ea59e614a7d98a6d8a785a8e31de9b8768f748c21a3b4b6aa687829428cc331452c31c8790e11a618b527a294f113d0fa434db49429ebe863a6e3dc7684dc91ab254d6f19d197146cf93716a3dd4b3cc21ea99a52c65f4a78bb9171eea5857cef1e643cc54e4cf05e57f3226cc769670fe60d532be30e6bcd28bf96b24aaf97d26e2fe4dcafaea26e9e82c4971532b55915f50d6328e19e3dc878a3b261823b478867cc151c67c6191354c4c4baafa0c354d7959cc1821cad1534c469ccbb123dd6329e1310f64394719e45d5f086a2e21a9b8f75654b051ca595f09b10e3f94f33c5f4858db2f62a663982628ce82be4f8f32d65d4cea62648b314b304ad05fcf10c35ec45ccf17f2ce59a964c41a1262a58a367c59b0e57ced0c99312be7697d1927eaba15a25c674cf0b595a314869752da54ca58acb4a61c52d7d3047e95f4e4df)
)
(br 146
(br 112
(k 9 20 0x34215f50ca5b5a61438a7eb4a10f39630ccf1de46c15f177734c51a6368550618d3146678a594756c9199a1f59d0b597f14630d9916f2ced6b7a39637ad6a1a2ee2dc7b95a0da2968693733ac286b4a384512a668fb6955931a2c634248d5f031cb517726e34c5a9460d47b48d1b432e31d37435595f433c61caf92325ea7891a86051ace9c98325e21e9fab61f657c60c7ba46a3ada21e4343ad7d1237d47843f4758c54dce68bbb0e1a633c63a4657c59d7d51c4dc91ab62be0d31be43d591fa2be668f74dd4f0a39231651295906787598aa3959714af97715926e5ddad043afe57c878bf9ee152bbb9a2ee51e1d0bbb5b0487781de36ca3314ac9d65ec7eafaa5848c6d99a19e458a59372b661ca30ad12ac6836c5b98a33ceb18e9faba0b533c2d4669a11b731c61a6e1a15645655d15d2c6e697e36c59c7b8335593126845b9474dcd30f703f55d235470bf12a614a515d2c66da96052d37704b78ff28e3683dc7f96a235ad5f53d)
(k 9 20 0x12a29628e16e129e6286859be186186699d610e29454874c5f50d2ba9b84bcdf9471fe9b90f56c30c9c94328e4b83fc6d042ca31e64d8b910e2e84583f8da4699e28e2dc7fa7e0a58a5afa36ad2154bc831c4b9471932d26f57d1b5592ea529be1832b64bcc30a93cc5b84b8798fe0fe5195b14729e9794b152678c73ac2baa789c94719e7d8aea1e0758cf5744ea8ea59b61b642c4f90f0f310e1e65190f18e10e778ae90d36ccf12e0f351c51cc31b6759a6628ac8990615593bca50a32b4548b6a1a3dc1fa438978dc9fa7b90f10f48c60c3695930a5d49c850c3693e12e1b4c32169e825569434a506d12a14752c9197d3f4629326d89e8c30618ea5b8cf15906299e7791a42cd309b9863fc5b90b08793d2fa5a4c31fe568c51a707f51c9781ac9788730c7f93a2dc3fc858b731430cd68b72ba33d0d2340c74f420c4787b36c5f8da6148694a6f9821520678eb314919e62dcd32d409f174c708d35a274624c2ad24f4ff0b3a9650c50cff0ad37a3ac58a8e2b64bcc530c5f4c294a2be2a452c26cbf1464bc35a5746d2c417726e1463ad475754b25e5b48d3146e4c294a6787584699e2b45745698628e9e92334c5a4624b114a6d9e2159674b694b17f2be36c36c698ef19e19e2e44551c28e679692b648d370f321633d4f5740ce19e48c6d8c5144318da0c41665b4918da144456b41ee6da1a13e51c5b457cad8aead2ac84f90f1527f89c94342cdf048cafa8e1e69faba5d45756936c28e57ccf1fe36cb492f3c45d0a399e2d221c15246d4b2be5b5470ff0ff22d5937c65ca38d33c453ca189bab22964dc7f93f19ea39de468ce86f8f112a18648c7fa1aaf9830cc8cf3827794313742c061a6e21cef21a42d6906d21a678db3144dc37d9912a46ab21593066f8f34e439a4e5995d414b664df10f2553d294cd)
)
(br 158
(k 9 22 0x1fa33464865c3f577306316a9a1e3ecbe8c4a6e1b92faadade1b943c7d9915b454c9b9892fab38684bb9b354cc19372fab1846cf118e3f47d93751c1e2c8a860ed6246994352d990b32622e445c34c5ba1e7697d43412a3427d4608ea7e8cc99a21e3cc7e8879871e23a9daae89b90f1fe2f63ea3c59d11b22e3fd752fead93f0ff5bc0dd4e44558c4fc8b90d1ba3f55d0304fd1c237478afe2fe67c8d8304769bea5ace5bc19f59cba96f1c2a5a2e16a3041be6191716214a648ed3f466cc89a610d5fcb743c2c657478afe64c1c2b39634e4baa6ea980c136c758df43c67c70a6e3c5532f64fd2f0fd18646c788fb26e5a44bc9bac64fcbd87e8ed5756b01af6cded5ac8d9a65ec70833c6188baf66e89b9c2435390789daceab2c2869cc99fa1146747892f2a676870ab210aaee64cdd12f3b4750794fd1d47884519a12a2b61fab39531835b50f07e93e54c448cf08aa59da2b652cd9afaba8f68db98b4e43b4fd06792f3b47f8a5afaba96aea90b1cb0f71febb83f44c9ba3343344502ab421fa878c94341e63ad371b6324698f127e3fc8792a1876244c97d2d614a5f5b71e25a82ee8797d1a64dd990699da86aea2d23f4434fe97b21ebbb0aad8ce8fd0fd2d6674c48a55a4baa8e1da46c1ba4bc5a92a6083ec9b8c33840f721e9f9776bc30cad9632ee9b9ba9c83349530a1659d565a5)
(br 174
(k 9 17 0x5889f2b24fca9b8a2b42f6e2b3a624744c495313f73452d5b5fc4fd6b1d52fa3c445c6d8ef0ef4fc51c9f8b73ac11a30d9d312714a9a1e5ed1b11b21e1be334f1192bf82b6e097f10e312bba963aa3c58714f2ee51d7d3cc2b6a393f5aced15b14b09931233c7d89b1828da9e0cf51d3706fa8e42c54ccdab6bf837d4727e4dd6b3741b65fc85a9e30642d0f10f0b11b61ec608dd2a68b97752c56c758dd0a79a95f456837c5d3ec3ccc779c0ea798ed1923fa8e2d22fc1d62c46d1ba19232ea9b8aa58b599a29ed682fccf992bc86ea166753706e9af45c1a63748719d1da6f8c951c52c7045d2d62dc52cd6afa42d3710f34e52c63a62f29fa15315b1d5c50619be1bea9ad622e36c6793f46c21eac830d1b57c2bea593f714b58fa8ca07118a4c92a17f13f254dd3ea4c59d3b457cd38569cd54c734bb9932d279826e4fcdf7156b07996b564a58ed6743b4c143421e45d532ee5a4192cb95b314168ed3f5850628a352c5f5370c5153714d685b5532fe37c750f310f2be45cdb03aa465dd47262e683246099d172a3bea29618a5c9375f4fd1872463f48d95f0c49e20df1461b4c519a2550f1faa597d3b575)
(k 9 22 0x1430c153ca535ad2853c64cd699d1b4d28b571435ac49930bb9e6a58e096b6950d1972ee67453dc534a9c864cb782d279a965bd9d02953767539315595f454c5a4f32d60e157d2f16a3141be25d3f71498814abba9625e5ec67c9f94b31452ce115f6b56967454cd698229637c8b9374e4174d28322978ee8a5b9a7d46ccc564c0c51d636d9f4bcc696f11764cdcb8aa98d18e297f57d4f05d14b3145ab5a0c39174bcc9aa6cd83dc98a9e57c8b95b1531c69bad6b49fac2837d5f12f1bea586fab60f331439aad9912962e94335a5f439aad8ea9c8918798df28ea58778e31b63ed5f2d61eeb182548690f52d5b06d9de3dc798df2c6a19fa1921372be52c639be2966d98aacaea034c58a9e10d30470aa6246a19fa5a838c798999473245c8b53f5750b7085a9e4c4a183edc551cdf15b30a09f22e3cc6d5d45f9a614327e4bc5f9be1a619e639d62864fc1be4bcb4a9e56ca9943624ce9c28698a2a63f419e3fc7e8b137c468ef1c23c4c50e11621c6868ff2d4cd5b43f4ce93f1c229e2d4d28d2a1a38a234d28cf4e57d018aa9a6e5acfd236c2806f8a334c7514a186bda72c297d09f94b272c2895674a1ab21c504f953384858c33f4b507e99a13953d133156d37425e2a408f0f621c5d0221c544c710df2a63c9522864bc2864fcb5714cea1a6282d460a1a11a1c59d1323f5a50de92351c979435d425e59d532665d49fb0ab686443146eb3ac288b843ccf146bb8bf88d946a393314b1e2a984a90d50d75564ed)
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
(br 154
(br 112
(k 8 18 0x19134a33e6441bea58a36f4caa4a1770bfaee64c7b5a1665253b23aa294c8937654ad1770f35bc99b3a3aa092a96ad9432d618733e33d4b2be565d56746642cca98afb325ed2317f33c665336b5790b339a5e42deac8f0baa2159d1592b6ca8a795b0d095a56cd33f44ea722661955bcb393354c44ccfabe50c6944e4cea1e57d596344e431a7b44ea72acb0a2de9e89c96328e33c58cc2abe29e3dd2315f1252d64cd5343d6d0266a7b325e4a593d49424657d4b3f452c9e856cbf18a4f859b5a79833de13566f4a798d30e18527db90b38b32c4bbac65bcb689189f57d395f46145a82cedc9792d65b53914a2250f15b2c654c598ce8a506e5632ee59cac9a16b4f6b0a5e405699ed6b726657d13a9ca9617e1661675dd7d29e51cad9a61660b145d4b37c52ce316b2c65e50f3f437c718ff50d45)
(br 113
(k 8 21 0x768cc8bcace2163b4cdaa62ce1a48b8b512a2942ecad5650f27a53c33d232be2ee9b8a590b06d33c06a4c44b8c15d4152ba827d754c4ad85489f33c6090e648568bb1822dc8b807b43d6728e56d450cf52c8714b53c1d32a66796b1565ed0f0d098d54c43abe53c8bac61635143054b10f57cff0a296b2a68795f0c11662fd4b1a4514515632f62f22a659d7528ea58ba96b57cb93b442c368bf2963bc2a65589709e2164583693e6494a35a6245d553059d7554c54c52ab25ed0f0988b35d45f4c11fea5a1a6f8599230ef1fe1632ce25c24c8694e7fa9648c859820ac9828b8b53c4266af94b24664a8614a3b464859c4f8b55e4349530b3a2621c7f9315d42ea2b4c117f54c4fab2a59e602596343d4510f14b15343c52d2330410f1de608b71a4d33b40ef2a64dc7b98253d4b3ccfd)
(br 111
(k 9 19 0x113314645751390c531ab1a9e4f459d471672de5155b14f43428aad96328e2ccfd15b05295b3145985191316656c5d486ac611a25d593b45d4c28c13251709f0b7a8e28ccb9593bc7baa617518ab38a515a0b1b12768b9192294588d69632ce35a58cad96728c8998a8b95308d1922cc929ee678b38a7a722b65ed590a784ea72628cf9fabc8b3851ab24c4d98989fa5ed753cc16f17967c5657b3045d4b90bcb3e14ebd8cf314f30ab50c0a933c4698a2625d8b1172519fea5810e7690b1fa2b4d31fe60c5991306497f19f5ad45226624b682c4898a312e64821a3b5e50f253876ace678de9a12dd7506f4c532267a72a982cea98b15d4c4868498b72b690d2f6b18dc8644ed0c112e64aea9e8ba97f06797619e518b30b345c7face05189b166d399722eba98558d4b01a63591310e28ccf2b44e8a991329419e324558a9aea568a994a264c105d4c293e644bd8a52b44e96232252c68486ac65ec52cb199b0c2825735535d427ca999b5aced5650f14b21e33c19b3b46498233cad9a660c5d4678872f21913de67d752c6c287e96f097182ba8ed3bd5308bb426345b8c91174c54314b2867f8a58a999b0f62948bb420f62c4cd9534c4ad96b44d5f0d30c29b31592f2a596354ca18a99e62a61a6a58bd887b262eac2ac63cccf17910d5d53132458c7f85ed4b21e37a5d58529461459ca9a7228eba959034caf9636cd7d52c34e65d4b28ece99e628b33ec234a98d30a599e59897043d7528a614c4a965b43cc8790e4f4c10870cd8f660851a1e5f83cca9a961313b4be90e27428a624ed1e646821e43ada3b41e652ca290e26cac91a1395f4ac946678ce9392fa12e19e56d1726c674c391a21e4396262810e28ca599e5d46098a928be8bf0a7afa5d4c5294f1)
(k 9 20 0x1463cc46a9657cad15f0772d62344b99e12e54c19f2962553336662c4cc458952d57927a13754cb5aea1de51d6d0971752a6a590b33625559304f334c33e15a5f4a32a6a5828c3396b05196b23487172678b68a38ba95952c5653730411a2b54b16f4dccf053d1752cad93748cf334c5d8b7314162be8799250f31632de57d3910b514adafa2b61b9322a287fab69c8c11e6b68b78798ba96f1fd2512556c2967990b30458a7a5a88d1a60c117e25d1726e3bc14f10b1f6b196f1de57d7d4e44e4b7ab25d443c4d89195f21e9c833a438ba928f30af9234e4b15b4cf3144e9e209f2eea28d78a354cc4859cbb9533128795f26e53c9e810eb396352caf8b395309f4f4afa1e7e857c8795b3f49b94f2da919a628a2ce54cafa1e564c50a99a543c8b95f10f4dd130af85e40ea4faea609fa699de0870bba96779822cc918b750c19f31626d37336ac9472a633262c33c3121bd3125ab1667aa6ba85e4a797b2de678ef22eac85e59d17921cc496730a15328e59ccf246ba8ba8d22e4c552c51c6154b2b6999e60baaf25ecd396f2b62eab388d52cff3b452ca2815aa597b33c8b99b2164cc1827e8a19621ac4a9de1fa254f734c43c8b8439de11a27a878ef3f42ccaf92350c2462f9e616648c9b91712e4d85dc7855343c9b9171de57c59cc297519f54c919373cccf3b4c9)
)
)
)
(br 146
(br 172
(br 96
(k 7 14 0x2a610f1f659c3b86689d36c50cff14527250d0b37c7b86744e99236ceb1692fa0c937cad14ac288a1431563dcdf14f16a27c5283348d15a5f44c8a53bc0d24f81509654c5296337ccf0cf05291629c779be858af8a50d35f41797054b2be3ed470a53dcdb1b40c534a6b4db14666827c53992698fb1d64f495)
(br 102
(k 8 18 0x77854c5199e25454c5ecb337c2a65d47090b37cd30d33dc384559b63bd3925e1631a65bcdf2f69e80b55d54729e43cb185a90f5bccf32603699f33cef5dc2f643cb32b622828ce11922ac5dc1a4559462d48799e56c5d06797b43c698266598cf384f7029d9f33cef2344cc3bd773065fcbc8ccaea52a9607b1666f8f716729e6984a9de1b60bb9e643d4b2663dd9d2ea5289997533a0ce92f3ccef1a6a58ba83459ccb8810ce96d65cbb9de1fe7b91a655690a58bba6634cba9e65a40b78da799a6678a708717762cf193343c7f833cc5933384b49ee2164bc32228d4b21ebb9791a633a164ba8a996f1ee34c2cad2679de9b8cf9af2c621634c4f4df5a434cc193356d5f)
(k 9 21 0x8108a59c2a615d6921e4b95b14357c9d043cb49364589f21a28cad09f05892e2ac50c9f1de228558b2434a505dc5995a254bf1de2dc21a52856cf32fc588b706d2ccdf3842cc2ee5989f0f337ca53dc0df2fc5b91a25e25e54cce90f26e5f4b712a4e8382798a352cb1a1a7580da4f4df2944a85143e90d29451828a58ca192e6f93a2cc759922dcdb1850b706fd452cca99be214e11d61c253c9ca1a0429364342ac6d54c5981b4a58c92d27b4a29752048694626e37ca587713e7b8911e609b856519de25cad33c2c643ce110d13e3ec598599ad15b0ea22c12c858f72cc6d16f296869c23bcad12a698b48b68a50d35f48d1372745b43842963ecb68aaf08778ea1e61d636c1e8de9c937c690373842b66f8a31de25c36ceb1d43ac698aa275c15f41fd7057d39a46837cde8f37050299d2ea2b4a50ba99d1d652baa368de8a39a53ac1d96f44b858bc21b63a9751b57d0b19531466f8ef06f9de694eb23437c4b97d2b40a333c6d12e5bc4faeed680f35f54706fafaa79371fecc8b69776b445056c7b14a25c5b8799691a628ccf37c2965d4b495f37c6996336c14a1ecdf19e70839625d3728e6794b0cf34c14637d4b2c6708a38d32d26d9d62864dcff434272758d306d9693ac69a1a0cc9927593a4a98a0cf3ac978b72163fc4e4758b799e19e2ccaf8750998fe51419e9b8798eb51c5fcf752cc9833d371fe7b4e6a014e57d1b45f4af8fa2fa0a31264099e0ff13c9c9662dcad11b0cf26eb795f4f442c8783685913e2b4cf0a98da758858f72cc4a9a608599e3fc758da254c5384b5)
)
)
(br 162
(k 9 21 0x19e56d4f2ce19e7b8ef06654f314b195b36c4e462c6288d0c531658d671fa18a5e55b37cb7a160fd36c29cdf19e3ac2a430adc825db9392665a169cc9ada1fa34e734664d6b42644c9adadb8ee98d1dd199684c9adabc8c89791d6c3867cdf1de336704eb5bc2ea75aee09f36c33ca316665c04b8a92145f0fa294628c136cfd06d8871fa6f9a606158b2b46d82598a678a538436c699eeb38608cf2ee0b518a678a51b63f47baceb58d99970d2b26b680df1a67e96d3847585b5671c26d9336143f4b6aeac8ac62ce14658d0b15607eb0ad09950c508acc8c39b95e4db064cd29393f4db34c18a294c29af59ccf1fe0ccbc27e83147857934a684bbb821b6ccada39259cbc9a133a3f4d2b0a70854d872ee75ab68782f2ad8698708c52fa6dace53cdf1fa02f2608b317eb395b2c62c4fd1792b6629b633c5e433c8d1fa2ce6d9c2878a38d31472de65cb195b37c2c66fa9e29c8785f88d1475f4e10b196f5f4cf3ac0cf2fab196705d28e69979384304678b11726d9ee0608c91793225dcfd5d470aa677a9609d07e94b1ee6d8da382c283f4a5254c10db34c6783bccf2b4588b5028ca99be1a130652c6d9027588786d8a316712e859be46c5f8d30978df2dc5f9d63bcfd03ac811de6f86215337c7594a2b442ca98eb1a622b321dd14a7e8ad04ebba1fa2b4a504099f2ce7e8ad655f10759fabc9916143bc9532411b54c518294db42cdf1fe14614a6d9de34c21628c7f9be34c6eccc8bf36e64ca5829c5f9fa304a53aa6d8da2ee3fc4e88d2967586d8fd254c55a40b31b4644a914a2fa17d52cb38a91b4d698a6786b4ef152698be94336cf1)
(br 158
(k 8 18 0x13e5f4ba95328e0858c8ad24b9472f6153294468b21955d46994327c6141fa6148b2943117d6b45d43fd852a4c90c92be0a537acc97b13e52cafad214b54c979695d457c6497532a5499a0d315651c6d1662dc6485d5992a4c137c066b165dcf3182a59ee1c52741fab19922c45c8614fd1a1304588b95d427246d6d1ee4fc2955f296668b38608cd2c64b8b189752c12e85abe1a68d9895a41ee2e56931abe9b60bf1ee51cd30b698250c26c978f7334548d336c2ea5a4cd3fc5a8774ca95328eb698d06db8234d5f2ea2a656caf85d17d2a4b533cf11672c64e49f8b78ff2c63c66253f57c34aa586249c99eaf95b5f4e1)
(br 180
(k 9 20 0x20d1a61b62dcef0cd1a6788f31d610a14e788b69873345b8b68cd644b38624db1a62dc759ee19208961c648f12b665cf30c954c03f4528cd34a85bb26498937c78ac618230e5dc58cb7324788b518a758f74bd4f19e0cd3bc679b705b90b34c67a9e1a6624978ff3dc34c54ccf33a788a98a996f3247f8c894f1ee679d621eb380cd53cf334c878ff1d6ad95f4dc366694ba8d98a35dcf304b88d19a12e334b918a799632a601d98b6ecad827cc5674c28d9aea7995f59c62ca78bf3dcdf16717e788ba8a782b4cd1622d4890498be12c4392e2a6649e61de3ed5f34c0bba5e3f4bf1be27c37d533243dc649a67583acf348c334af854cdf2fe1be18a2e58953c54cd994f4bc87b2e33243414e43d8b33e6259d0869922e460b0a10d37cbf04eb8266486afa53d6709709730a27cc116229e7783354f13e699891727b9b6192177246628c117733431667cd09773343e9990cd2ee608685d511a48cc51b59d1dd342ba80546d0fa0daba87887d2d57d0798df06d3043486f992be95a0ad0cd2fa2b4f32a6778778df57c8105a8ad5f46099d614cf52c0629e6648ddb0e6f83ccc1b0e6d8cf26e2da1e248cdb0c891a294788f73ac36c649913123c4df53c6fcc495b32ab185f86ccf337c9187e8304f7674db02ee4f91a714d298a6781d637cc91827e8cf6154b09196d704c296319b36c5b8df57d3f)
(k 9 24 0xb3b5a2ee1a6b38b3ad635e2b4ceab61a13aa19ecf9b3334c699d57cf11a138a2a44dca596738acc8674d38eb67d957845dccc8b38d39b357dad32ac883ed912ce61c5b891846ccd17e0a919e5f8c93ec2a44b8f107899a21e3ecfd14e2ddad36c1faa19be9fabe4bc0c998961cd989736c758df0eb1be5998343c1b63ac85a1e69833c858b31a60f66da1e91836d0f1beaf8625872be9f80cd3c5dd32a4fcdb13f3cc698eb4cc97ab604f8b1314609be34c3dc314f31a64fcb199e1820b1704cc99a6d8312c295b1c2998cf1be58d5f1911e636c5f8789d650d2353c0f748c6f59b5bc36c6792353cad93f1230589c236c8d8df4fc0b736d3f4cc77abea383c5911474bc91891abe43c19a614ad99336c6e4e12ee197304c98eb3bca3a661894cd6354d6d15b0c297753caf95b4ccc9837a6accf59d6f15b30a5fd6325e35a6442cc698a333c1fabb8708d31b61b67e99158cf70d319e9b8ef18921619ea58f10c11e2b39852ee0cf1b6cc8c996730a69ada16a34d9126ea78c4991246afa72be819a64d0f36c758f30c12ee48c798eb1dea18cf25e03346d9e232486b42a986690d644d29870f71d69184cdad31248d5f51c32e624c2b165dc18a6b4c495a43414b3bc6f8f333ccd1891de6daa61ee2dd631fe2c6684296d68fb48c7fabe2be48c1b6af9233fd434e575)
)
)
)
)
(br 134
(br 186
(k 9 21 0x5dcc596f023cfd3dcb6aa61771927bab250c59c5896f09b97d5dd5945c4cc3344c4c552c564d316928e48c2a658c7f94325c52ca1ace25e5b85fa8e5f4c10a318a6486b4c134cfb0d30ea1cb5a4d08c8a62a5819a58c60b4267cc48c543cb4aa625e3ed4313114652cb4a8e7e821cb1a7a39a335392d217d2d2262714951623242a84b8ea7ea961f652d472b27b9b61594dc9e81f69c8f354cac93128e6d99e27a05d3047f8f30d333ccd1fa14357ca99921471472ce97ad24e49e96f31258c4f55f5f42d2a992f65452c988cf28e14713128cac9b632454ccf6b45a57d079931296b4865d6928e4bcc48cf272beace2ce28c9789909945c5b8c9054cdb13ea599543c970b4a967f98a16952ca99431430a5ad2714c10aa2a45d14b27a4c8a393138a50c4c4993148508794b28c28e6d8ff5a4342a5a620c503d0624b86d5a40ad684c8a5e6b53132454c3489f1122dcd3051d31314b91663a9be0998ca5488708a0ea2a8a19230da5a49515328e2142a4f312a246a199a1e633cb514b2460d26d8b51627e89894b2d65b40ba51d6d2d22d44ab5a0a951ca58b55f4c138c16e2da5a4ac857c4ba966f8c38bf3fc32ea58b743cdb1a61b32be4dcca9592fa9c99e6286f815f735894e55306f8cf57c7da8e52c624a185d0db13ea5a6207990aa3898a96b482be9c81b6a59535a5ad31469066d4b2be4dcbb96f2c6628b5272be9827586f8b721e0e2648b91b631219e54858da13126090a19e3fc7190f2d434c6d92a1b32f6628d321e18a4bd3714757c45c7f95f50d5915328e48cac90f5b4ed)
(br 172
(k 7 15 0x2d23369c9ad03352f2b44bd9d2c62ce5b4e686d8df805395f4384699532da2d22643153f2a613f384698994ddd91372fa37ede8953aa0cd18a2da5bd4727e9796b5a59d28621e4dc17d3ad3722e37cc54e59504fc629be09d16e314df10a97ad2056a6e4fdd964c4c84bc3666295f4fc9ead2ce8af9a11c25a58d19d070afe54c1d5704e14bd6909797f3cd772bea58a9827eec9c297ac618d5b416e3a8b534ccf83cd4b3365f4c54e585)
(br 182
(k 9 19 0x28c8986d1b61da9886a5ad3827e9ed5041fe12e6d8a0b966e8768fd4c40ed5058956ca9a5e141624cc8a092f22ec988ba62a18a08bf0ad9893266da2e3ac15f36cff1d6a18f34cc4bc7e92307eb0e1faa0a9e51c504ccab6286afa7e053cafc0230efcb5a1d43697d5041f6a9a8e4fc1b91760bad68510ea6d8dc93f3858914727ecea5e1310a397e1d4699bec4837d4767453c99b2633a669e6b48cb837ceb27eaf86d93f43ca08af8ea06f4df1d667a9e4bd7d17d2ee37c67a2e1771d6be9e69c83cd8732e282386504c553ca38b58df57c0ea2d497a824fca19470c4a824fc5a89f8b550d5f5bc3cc504af8cd4fd8d14f25e5bd7b0dd1a619f2f6be88b93f504c398a22e33c33d3f57c1d67f8f319730e3ccc556d39714326b49431992825a43cc99aface9ed141714504fd1690a092f1e69fb8a0f645c5a42893136c5a4f319a34c3cceb3f41504bc8d3921287902a9c8648aa10238a5f49c88119a7f82fc40a72678f30f325e7696ad2817e2d43f4c91c2e0ad26844bcb49871873125a54f4fcb787e8df57c189326428d353c53cfd2d69987ea622c632248cb4a6243c1927e8f34cd530d6ad26f4153795bd25eb79332d67b437cbf9872d6635c55043721a93758734a1b618d7142d5ad37475a823d2bea9e1fa3ac588609413fc79ab69cb0a21e12f3145aa824cca981695049888ba8651cdb14334c9f84c50f27e45cdf13124634cf30bf27e7598a0d33ccb53f416a7e8879874fca389190f54dc513f2d65bc998f304b92f0f337d6951ca1b3a0c52c6c28894e595)
(br 180
(k 9 20 0x6e8998eca96e08a5b226745d27a1171fe33cdd182145ad0dd19228e684c583baf61e637c37c97a9e5b82c66d9beaf98207b0ce27a184b31766689716e1ee3826345b9b63acc11721be36cc93f44bc37c978f33047e87996e2e4850851be10a29653cc8815374fd1d91e6678ad17e2e43f45687e8aa02e8aa37cfd2ecc91892be4fca584f8f325e2a8d29f90db1e6c49bd3829e83f47d90f27a1536e4afa966d8ba60b0a5286e8bf8d32d64bcc91723a84cc1f634cf736c70a9e25e384cea821e636c36cc917213f22e7e99a1fa2b6799a60a32fc388d33853d2541d66092f0668d33ccfd0ea5a8674f30ce9be3cd2f079a8e5058903cb36294978b71e62d4fd19306e8fb1e61897043a9be97a9e4cc4bc798708bf1d634d3719f6dc38267465d2f175f152c1be33cad12f67cf8897b129f87993f076d4b29e21e2a9b67ea6214f3ec708a595b2a6674699be5ad41614c50a794b3149e98d131614262f280948994137cc516a21e3dc2826ccdf59cc8b0a1bec6b1227e214a383041d63346fa9662afa4f44fcdf989614f367402dcdb5f4c11923347094a21416e528f30db1826e8751921c128252875385850752d41762e8f2982372ee8790ea1f658c0da2b4ce9466f8a7a2614f37c519e6be98a97baa0f726e614d19630a0ace4dc8bab67e81d67eab668d47028c529c23ccc5062bb262ccd11707512a3cce10b395b12e67c98a8233ea39b67ea5e0ad2664c5535ac13e32e59cc8aee2ce4c4c8b5a37c2fcbd8b71c297a8e0eb2b67e8b711314714a62cfd37d4167595)
(k 8 16 0x20d61464ccc8a58b518ad299130a655632de34a35ec4abe02a97b0ec9a937d8916a12f22e6288b9c23245a9fa1be3ac7ea72d283f53925e19934a7e862a72bf897b16caac628e624b79951470b18c49362946948136c70a2e4dcfd16a1131fe6f87e96f36d2f56c72452cb19fa4bc625390999bb3f4bf99733acaace2b657c624d295f31a4bd6f15f1772de978ad37aa59330db1fe33c0ea2d5676b42ce0a559cb79f66d8eb1ba45cc54e58550456cb598d25e52c05abaa59cf352caf897ac619a2d5395f53d)
)
)
)
)
(br 126
(br 194
(br 162
(br 110
(k 7 17 0xcfac659da916b7445acb3b42c382dd1b12edc829cdb1c23259b12f19259cad9771c2a5846db90f7705690db06d8eb1bea985312638c9997619255836c552163248d9662b461ca98531c64ccb70b18930b61fc4b9b637cc52942c6d095b06db0e64c8b8df097b525d8d493d392649022ce56c9713d2b4cf8d397f6442541b63ddcd37a675f1322b4b2a08586216f6dcca9c137a2dee486dce4902f2c22d4825e2ab82b481be2c9922ec164a56457d)
(k 9 21 0x163324709c1058cb3b9e9786d8eb1dec98b3aea0b2175c1262192385916b406d36cc118a38436c6fa112c615a46c778311c23adb93226494a1171ee3bc60ceb4226489f8ef422628569c24c4c8b2a0b49311126556308587b25e69cc8992b3860cb19922ac5bb5a51825cad84f897294c954c5984b93116722e25c6d0970a62eca50429ad3cac89790a51b425c5589d176409920da0c5654c916e54842825c7714a14a648bf1b44a96201ec956e4b48ba3240b45594a609b62da2fcb18d69772c6dc8b1b4a0db15a5fb222b658cc93b41daa986446f8490773eec38b754cdb3bc58c5b89b1762c4f70369ad14a2ecdb14e2b40bb59d5303d855324a30c972c569be1ee36cb71621da2b44a86312636c8d97e7082fe46ce112e37c588b92fc5dca985489742c7b9822ece343c1766088d8ad2ccad9a50df2a666cde862b820db15a25461cc564cce9756b5693221b6254708ad18a6443244a8ad43d9506d1922b4628c1166769a63ba6ec5f9e533a0b125ebf99d7043144e4d496f2d258d1715b3bc7b8dd939644d35f429e8b95302d2d68812c4528b345c322b49a114aa99be3963bca99d60871913425a4856b46457d1db34e528b48990248f63ac438ba053a6225c34e3d9d62e8878a7136b48c91b4724dc9a12722662cea9bb612ee09a729445c58d2f1ed6b57d0ee9f1272e09c9164c50c890a15425c4294a1171747789506f8da7043c94a5f42727792f3acc51ad422409622fa54812e21c5d14a66db72a627c3bc5a4a79633dc2fd670a525e8b8da2a4c136c254e307baa67444f8b10558bb1262cc7594a6488b91b2ee4bc5697e1be45cd30c916967c2ec59a362b5ad072cdb3dc1ecbba2ebe9c219336cb79632ea2fe16634c71acecd8ab0c891b1de8baee3aa4f837c75ac69787dc77a5e43c32277aee59d533b54b)
)
(br 186
(k 7 15 0xe31be58c57cb18cd86cceb4bc2d5ad0db58c18a6f45a8baf88e2b22b48314df0af98a09b14a254e298ab4829589694d099136d3152c59d330af8c94f475a6e372644778f70644a532436c6f9da9e8154798db1127b86f4d699238d375a553)
(br 158
(k 7 12 0x1be19332436cd29a13b45aa1e1c6214b796357c3228795f2c664cc6aa631637c588c906f96269859c8b9ad36ecf98b3cc0f64e86916238a6258b2626d85d8f896b33a699830871b662ce357c42cbf90f29664c97ac61be36cb18950db1361becf9632941d35b51726e1c634c5519f255c556d69)
(br 182
(k 7 14 0x246c486d8e31be858c487096a37cd39a56b4768c38538f31bf58c6fcd986dac63cccb98a2d5690c88f73ec629a50d68df6248dad2392918ed4fc6b4c49934cd4f13338a2d237ec3a7ead8c699f2c61be988cb8dd96332619536c718ed59cbba1e3262d4f74cd530708eb1be36c2ecdd0dc8dd61cc53ec58cdc9915f4322878dd56d39)
(k 9 22 0xcaab653c21e3ac528bb314af98b03cc8bb26588759876447b8708758db2146287d9be3663846d85f8a31e6db83bcc90c118a45c649ba17670b2618a3741a9be2e87586e98958c6f86d8b70c9384324df54c14e2fcdf3cca50b56352f53c16254c628759929b9171ee192384d7b220eb32425e2acc91b434cb90ad92f146214e29b66285885892f2b6648b90759921b4c51541a8a98db0e29b66286d96264445cb90c13226e867cc48852fce1254191254ad92f384798c506994e6e96a2e8ee86f8e31bced8cdb726940c53ac34a5e2ce58cd98d9b9aa986d99f38acd88d9536f43accb9e72de7159d05d86d16a1645d06d10258bba39a5fcceb720c136c6f8dd05d0da70b12e08709122b61d6978ec8b9625912954b18d15a16a0488106f99f1b6648bf16a0623acc52c40cfa9e48cc52947906e96f7c4950b9192c88c483dcbf1b61ee79a961891e646cdb25cb78df1753f0c9aa658ca584bc32605459315e91933eedc89fbb2a7834cdf17e38c6e8e114b27e1b454ca782a6d86f8eb0978ba1a4369b629653c649de1b60a98ae082fcdb9c234c374c52be5a8518f31c20db1c22aca336676d4b12f14f46d632be3d257d370c54fc950b90438eb15a3bcc90438b715a649ba0a81766e8b11c23bc5d254384b5645ad0db0ef1d64bcc5aa658d955a43246e9b30bf3cc65c37c6d8dd4bcbf91712f2d41b34bd973154b07b5b32365fccea96b396f05d9923dc6f8b51ba0db4bcc4a96b182fe4bd4f06916a8b88bacea5ab657c296708a599234c374ce98962c368a58d314b374c52de59c1e645d4b56cafa6e1b32ee06294a6f8629ba3859f1a95bcc3ace10267cc8ac69cafa052cc51f67995337c0a513ea5852a9e54c2492a1b76b49f99514a54c0d24fca70a58d254d671b4c536d31)
)
)
)
)
(br 74
(k 8 18 0xc590b1b61b60b7294349766e852cdd10e698798db1ee6e434c5dcc59e62c66d9c56842944f0d266845ca32de2741e8af94b10251ccd0d32dce10bb98b216719722d4296172b49a63145049885a5470de5f90f0972621bc9f0a348cd3852d69286199734b496b4f4c1048ceb25cd39626d84c45a459c29a1eca833aa094328e918d26d8ca8a099528e6d9c60db2a6d69de0a094b3dc58ca5a1e6d852cdb3bca53343142d26d88114a66a2e2a609e90266846d4134cb3036d0f1de6688d8f34f4a5038cbb96f25c40a1e4dd231d676aea4e419f56cb796732a2c4db0c138c1b49f9c228e3848b9672a65bd4b0834bb0ea2ce4c47b94f2fe675ad09899d6b43cad6a9e6284b8c129474c348a52c4c88734bb07a214ca8a5374db0db45c1662dc40b5a70ad20ce98252cd68ccb9a3a639a675ad2963dd691311cf27d411412a4c883ac972c4db5d545)
(br 54
(br 186
(k 9 20 0x13124645d5f71437a644db0df1d6648e31d434e194a50a98cd1b628c69ad214a59869aee1cd2be58d4133a5b4eb32437c69854d472ce27c878a2b4e6d98a17d2d257c5f8a2a1e6d8334db34c36c699d638cc10a39ee3ac3ad5f05299234c66aa650c9b90f1c69185a4919b62cc37c6697e1be628c106292e2fc6f9a62c67b8515693bd1717d16d38a1ece692f5a45b5532867989e89e8c129457c57d9d31459cbea8a76b320b3b263ac529922ce3acc52da57c3ac598afa626f865c3156733a57d4128e5b49e99a0bf3b40eb13615c478ba48cdb13e2ac33aa08df3b46498a0542463047693d36c718b30268be648ea194a97540b33ac568d33245c9311da025c4d96229c5587111e0cd24c4d8a596725ca30eb12e378ba16345c87a461361bc9f12326252ca2b4e6d837ca5ad213eb39372862daa99e62c60bf3ac778df504bc9da12e4dc34c918eb2e4c931406f5b936d6f1c6b68316a58df12e1be7588b9366d89f04f2acc50c51be5686d9661363cc1361d91737c778779d65886f9793b406f8972c4978a35b437cad17cc91d5ad)
(k 9 19 0x16f6642c406d9d6a591b1de4cdc1163392cc83bdc176498ab616328e4bc99b82b3baa1472be5ec9f8b78d2d69c10aa15343c392ccabe0a7b2626248d631474fcdb08ba664fc2e4b142c19a6d8ef2ac48cf30b927e64b5a0db3121b63cc91a9e57d3f372e285882b66db1264d331be189505635f5d55b409614b2f61debbbaaad84cdd55b57d67409b19a6b47853f36c648eb0a337dd55e42be246dc87936c798c487501d58725c64ca7705c51622be504c48294bc9c553d995f53904f89737c9b82c4df10f26d6d3320c39473bc879b63cc67d99155690648e16e42ce54c6091736c3046f9a61827b8ef1c638414f0d226c5d13e6d9171d309f8eb834778be1f4cf99227e3ace1505ad1c10f754c2fcad8b30e994f33ed68a9baa64a82e28dd0df33e46c37cad1910eb6b4408adb32332d49921c2134ed03ad4f2ce58cb789f2726d80ba4e4db192519be628ce99f15b2ceb78c396715651cdf23628e5bcb199f64cd31672de6743b464ab60c99be58c9796f314b3846cc532276836cf7385c152c37c3ac37c758f766412992382664c11171be629babe86f8b3ade1ee5dc1a6bbab618732266d9f0d35dd6743c36c8b86d8df59ca996f1390db21ead8878f759c56c759621ee39a5bc9797e70b82a5af204b9b62ac778b33246e4f087bb3a6442fc698b315a708349821be38c2e9721a85982da6db72644c91823a85bce689b36c6499d31416634c4f54b0a59de59d9336c14714e3bc1e8d2294db0478878ea6d89f14a6f98a1b66e8878bf2e443c7b8b317e70b821be1de34c708708f76749e9cd3242d67b90f162e08015214c937c7b9172e48102966d8c96b4c88e14bcb585dc38563236d686afe8628bf0ab13e11717ca310b1562242589b34c598598c92fc42cdd0a5314df05984f8ad14e2cc37cd31de2f8a53242946e8ef1a6628bf25d995a545)
)
(br 64
(k 9 20 0x27c98b0e43ca99230c906f8ef3246da1115b375c150456d39036d47282d6ad2b68709392da5042ccada7a38a2ec28ee084bcbb5b4694b4a7a7090b37424637471917216878384799415f4f7334b507085999a0e313cb516e2e5a50cd1c133a505a5045ccd50595272be94a0750db2664e57d34ca58a085b8aa1330f725cb71be0be25e1ee45cdb0db42c708aa1992fe4cc551245497626652afa6e8b10bb3b435a4fcad9b63b4778df1a5352685411ba0a0ada735bd0a222e3ac6f8f73757d0d6b7a3adfd3245f437cbe9925c83757f2b65bc25e37c648d3375670e16759510f08d06544ba5e43cdb1be3dc36cca83d0d45d0e116336d3d3741be7084284b8851be6e96e1c22ccab08794b1ee2169e8aa0943286e90a5d9a621e21e3dc429a6d6810a699c2568b104b8eb1de34c3a865174128b135a1935f443c3ac7799374dad2fe0bf993664db59cc5ada1995ec708214db34262c3532a1559d0e29ad0ba29c7b89f36c70a7a0db1a6cc825c7506d90f1de34c5d1622ab9b0882a659cddb5a332e29a54bcb599d32afe9921be3acb95a54501d5a128a7643ba2e8a084bad2246342caada4f4750a08ea4f4ed15acc99206f9a114634d692de15433acf9b357c14aa094358c29424652b9a5a5532dacc99a054cd3282768a98e33cc5bb323acb51720b68fa28c2e81fcdf09187f34eb687a764753245c8cd0a092f5b4b56b575)
(br 214
(k 8 20 0xde9413e2b6826cbf39a2ee9e846cc49bd5b49e9c22e417d34ac491b384859ba13e6696a2de59c27ed39431d364c374b195f19ad28de8df1bac4857d3f286334c49672a6e48b7b8a70437c59c5bd53724e09a55056d33a1472a6cc9c96548457904989b0a32dc5d89736c6482fa6f8b736c4b8ea2745a83a86909d0ea1ba34adad299d14165569013328ee6c2228b3262428c7682466d87675a82027e1136c28cc90dea386d98952c734b6a82b4aea6284fc99884491b9210e6ea82664bc867569097ad24cd531c158d950dd13f1baa09c137a5e425e324db05b9b63aad2e28cc8dd2c670453c7786d8eab4850563655a5043c9f1ee42c5b9a63741ba8d9c25aada42842832287854cf8b92a0ada5d46742da674f290a1663a9b61b6e69755a4c9027f08adaa09bd2fa19f27e33e8d9b61b67786497f1470c954d4f1260bf36cb72f67583bc649d627cd30db33a34d0b5a4c505f8bb13f67d6d38545)
(br 224
(k 8 21 0x11b2d24cc38cb556c2decaacea083144bda55a54f19558c1473157d08793f266ad96728e54d955b40b537444b2a5a4e2a7a0214a521e6d9761be2da5d9c22da26cb717914a214bf10f10a504ed0b697d3926d8504879b63748589928c2dc7689716329567315450a085042105a2e456c8798a0adb926445699217458d990c90d22acc537450442842b32635a10bf225950325955049c93d28632aa394f6945044e4c529e54dc514133227e3cc54ca38572466d86f8f337a4d86d9d62acc51d448ce28ca0ad38a708cd18a1e6314ed0ea5aada2da12f099ab65dcb396306d9171562e86d8b21a4dd504bcbaa62828e7086d98a58c44a82d284cc5a94756cb1b2abe82cc759da0bb8ef28e4286f95a7697e2e41be342a09da628714db3046e828e2b4e12fc5c836c858ab504c518225e38c758df11a384dd5f44bcad870ace036c8bb42adb9aa5839a7154b2fc5cb22326754de8e15f579514a9)
(br 244
(k 7 18 0x57dc533a1642725ecb1b32262724d4b4a0a956dc55041533b59935232257c0afb426f4c5322549dad281474cc9896334acc9c93526282ca725057d14133a2a6c8b8ab6830e4e55b2ce2de56d47036c9190f5bcc995258d535b595054ada2958d01ba98b0e43c21e7b8df1f636c3a952ca8a9b8a9e819d4f45b94ad298d2da34a62864d6d65569)
(br 234
(k 9 20 0xc539a09c8dd3c2be9f131428e4e55b2c654d955b42b6999391cd58c5a9915047158d19f1c231442c4c4bc99d59c4c4e6ac6be8448998c50aa6eadaa28b19314f40bb5044b94a12433aa096d3145a8a393d1925b4cd5d417448cc915a1da0ca1c22e46f4c9059176384dd6441b66e9cd6e42da64cce8ed1721ab92be83acc91da36c37c3b4db59cb6af20cabaa8a2c648c9b86e5795149e9a50eb3fa73456839aba9d6a08de9c52fa504c89a532ab68c89a11be9e992166708ea17514b13324642d5f2ce2ceb1848ca0a2e1d6504df14f2967794625e3bc6f9f6be84e446d751744eb8a2825e4b68ada722a648d751a358d9536c5b4f30adaf25f428a878eb37a2c691ada342624bea827684b85713e09b2b64e54b1823ec919b609710e29c919b67587789b2ac7517533a1b63ad7906645d374bcada6498a0ed644324b31d64c437a1d6dc92334a224ed0504a9a1e4c46e98b515c51432820f74cc569ba17e448ef28e4e498b2ab683745c8ba3b43aa7a624850878f338c6e86e83343c9ba2fcdeada5e42b53927a708752d4a9)
(k 9 17 0xa393f684a08ea628a092318957c384b5272e284e4bcab64c4b39476556d00eaa0b22769c50ca8ed64467567296bc8dd51414b71458d950a593d624ca9a144a6445b8ea6d857cdb16d3ac6f99229679aea2da6249c99109f9432c654d6d282ca85bd417141da1d5954f44c49b9411762fc28238851cb19432a66d8f326e37c5d31438cb50f71de2464bc598b72a64f4769b637ca08ea2461c468437d3d1a1504751232be3b4bca113b262992ba8cf9833225acb38324718ef1d44483541a0ea1a736cc12ee6f49fb72b68768c51bd59c735631a11125ac989675d54106d86f98abe9baa28295a5053ccf98ab48cfade312af8668b52823665dcb795f675a50d392f56cb797f2f258d95272be856cc508b97725e4cd5b2ce50cb1953654c4ada17e324ce8c50df3741de6d9a62725fc989dd18a6756717f2b6644b3ac610b166ad8c8a1ebc8bb8b333e0439922dc7086a154dd136b6810a528d336c5b82744b96d10a26cdb1a511726d8b0551dedb85d9b733a34c8db3e5acc9077afa3ac5ad950853ca3a8a51e51a63750b3156951416f152154b68ea13d25ca532428622e37d632be6754117f28e5e4ce8f35a4b698a13d3b47196a3362d2bb96d25e58c3269e8ed2daa99433357516599)
)
)
)
)
)
)
)
)
(br 162
(br 118
(k 9 18 0x694c50c2a3669845cb51b45aca99022fa6343245f4c89790d4a9099afa294d08a08b19672b6be9a11d55e4a946cd68bc9632ce2fa322b39792a42c62dd852f259d7f11b1de34dad7b459c54c5e56746c11b5f4c6b326845fcbeaf300902078b3661ca0ada5e46fcd799b2b2614c39417b56b0879be2647884fc989be6485198a0bb16e2ccf69be6e8ef4bc5e452ca935aa195a39a3c4b398d0e0b4214b5e4bfab2374d28f16142ce5e478b0aea8699e15f40c45657d336315e505bb0a9e825e7897d2dec2b5a0879d515b6157917443d3d1fd30ac697d2a40d09bedc8d3b4a25ec3ada564a585b4b3a364bd7d0b585bd592b6bcb826341a645d1b06fb8236c77a5ebe8da0b3a1eb6834d672de369436b44bc45cb78c39630cc9d313eb3b361b659d2f2a6b682f2dc86ac6a1e3c4a582dab3a365e436cbca5ebe953009820db2265e4a9836c77a826442261766da823754f46c6846e9534bc3c5435b4a58384779a53266dd7d2f621e5b419edb9a10daa08c89791dea9a36ad85046a48bab631aa9b8210f70579332b5b8a32e32a684c8aa62f265d6706e56725e315413925e56d037d596f5089f13922ce58c2ee4bd593bc66cbbadadc85b4a99be4bcf10336684df5b4cbace54d410ef1d30cd9a12a66f91b59c54c78ac6b6b22c280bb8f159db95b477b420f29beb398d3da36652dbd39aa09020bbb42b684bc77a9654ccd9632dae68d796d64459cb192f5f459d4166416a69cc52c62c632eac9b962c34c778c51e268459d41372c28684c996f0b7ba6b194705959c3ad2f16761425ec2b72a08dcb323c4c3adad6845cbcb7a4f4b19cd2da54cd688150d75)
(br 110
(br 194
(k 8 13 0x18a978b519f2364ab0e34234d4b2b20f75ac858b496b0bb12e28d674bc1c2b39d334e56d1b67434c5fcb58b68d0a964c8ba704174a5ab212f1756905dcd28aab599f14b2ee8db3a6086f8ac9c23043426a5672d65b45d0384c54bc0ba708ff5dc3847b9a91feb3a961a6564f103826d8ba7083845d3dc6f8b19673fd874e425ee08d392f0e15fd913521a715b2ce5dd1b1ee16697b82ce8675a92d26e4c102d45d7b4fe9bd1672c66fdb916d17f59cd7b2237a734eaa82565395f42dc4c85aa3633a6f84bd0b10256859c59cdb1d6708df0bb16e6784bceb19e37cc54e4a50a0869d676743c4ad4bc698674c39be12f675695ad95)
(br 234
(k 8 16 0x8a2a41a628c54afa5699e1c21ee33ca32ec264c51171c22821c536c9e9c267858ccf1d67f822e324cf25cb3858c598a333c58cdb2ce7fafa8d859cb18b187face9c9532a4b70a99b65f40db59cbba1e2dc1992ce7fada2dab193d5f5393043fcdf9672da66c16e87aa637a67c6fd63067ca0ace2fa6654f0bea82b199e2c68bada9c9be3323ba5042722b4a91931af4e5995f56327e51ca582ec8b89f1666f8db0df1b6beace54d2f1c530e7742b4ceb32a18950bb9c23fc60827a5999e6f82dadc90b30470a5e13314a22897864c6fafa7f4ee88a608be8b39dd5dc56d4118b0da97b3a33a1a6ad93118b4f4114d2b22e2b321d3664590b721e1d63dd2f37211a674c125569)
(br 84
(k 8 18 0x50c6f84f48d0db2b6e2a1e33a715410eeace1e5390e2a7246cb1b4a03fd6730e06270bba9c86f6012b444c372eeace6959d6642b459d9d3ca11b1b4998bf98215a97830659c5d3ca5b51b25ece83fd1b1b6e2b3216d266cc852cb3a362da97b3a7b446dc57245dc36ccea5e715b90de9cd18a2eeb3ada675395f43fc504cf0ff1b654c70b8a29ecc81e42962eeb3b32ce9ed056b32e2a361763ac6da5e2c69cafac883badc93943cd2912b0e504e297d63425ece9996546745193d2ce4bcb79631821fee28dc9674e5fd)
(k 9 22 0x37c5f42966987f94711626451c8d1a627a8d9be2825ec709c54e4b333c2722b44c97d33cb502e97d1a67b84689b0f765cac9433fc27c6da1660812e27cff5f46787f9be3849c86791a6284bc2ec9796abe8a507091a05f16652c8d0b32360d57d324324ad0bb96d46cb599e1c2154c50565432266f8b312f13250ceb0e10e113ec590b2665d81763dc854bc4c9b628637cd30f729659c0d56b33c45674674628550c206fad2de846b3a564850675593fc6d9cd52c674d2810f27cdb2263dca5809674d2bba0a1bbaceab22b2c688a0468b546d9b2ee27c8586d8b703a1ac4fa5ebe98219e37c5585b4cf1c2468db0e11b66283840bab3a0105d9c2c39c95b5dd1146f4166678db1545a8519c21be6288056d14f29659cdb99e33a59cdb1157d0e119e52a7265434c7097f0678b5176708709a62dc85ad225ea981eee08da79461d9d5acc6b8acc86f8c507f89f30e30eb39415ac1fe2f634d6916ea097717759cb596d3a28d81febd96732459c5da163842646d96e978aca861a62cc66c4bc5bab21a6be8c5384085294bb18a2dcdb1fe9c8bf8978b71a6b498d71599164714156468a31365690b19d08507a4c8572dc56428cb72da598bd8c1ada59c8597629e59c8b85b8bb42cd315932a59cc6bfa1532d26945d83693d665c504f47fb8a6f5c116a5688987face0ff3854b67436cc58a516a775fd19d38ac68678a39172ce6f8db1d6bea361591662da59d7d67454dc5062d9927ab496d17f2965b4b3b3a16d7145299514b5648515a5da5e15a4c43fd4b1e2a19021393fc3846996b43c0609b65b8e12169782146d9d63851b5a495)
)
)
)
(k 9 22 0x2962fa2a462cc894352c1176e54b2169c9c243c087a169c99e78856d3926270436d99153272549a50ef1c23ac0e159cb19536e42ce58d755a585075b32332b48b233a1645a86f83134dc119b25e58ca98a99d62a677952ee8898a93c4a0822c4f9be0d396332e6d85ed6333c58cff0ef324df036ccf37cc116328261ca79d6384788da01922ebbab48146e992e5ed411e2d08978db1fee48758df336cc8b2392664990e112e304679a70778eb1b6b4a8eceb5a1932d269c6d22627c36c1be44d5b0779a628d690ad977705592ce36a362dc14b1170d317eb38ff37c6d46cc102c6a58da2a4db074cbd89f192294df1d636b3a978990758ef1c92ce65c77b0a2ce39acca8219f2ce679e2368528b20614cf8445dcd36e45b4b3b3254a722c662c6cd671cd4c5755f41691c25b4eb09f4fd9d0cd96933c34d7d0cf1923c4214b78f11431a66f9de45c34c52ceb1821d644c8d88b9a66f8f114b50dd56746d0858e15b4d09794e41ec3bcdf2861be50ceb1a61a63ac6f97f0df1a6b594305f9be3acc11b42ce1657d17d1a6ac8165675b53966417634ceb1e21467092a4681524da5e2dcc294308d8b72864bc5d097a963bda729e6d8be86d0590d221c4688baf627e5b85ba2632a54943674df15b12f19243c349d62b63ac558da7086543bd7d36c43c778953853927428c498216549360a91924daa629659c54a2650c0870849700de8b9361fe349623685f4a933c469462ecdf01a423c5d37cb599e42c548ab19269810c9b17e50c37c9f86f9395f43a9461be4e82e8752d4e1025c8b936588a51a62a4f12b4c5)
)
)
(br 110
(k 9 19 0x3d8b50851361a4a933225e9fb1230e43c3ac1d62c90e26c8515318250c9f92f2d5c512f28e2a42a440b8ad28624979594fc4bcc6a824cd851472a6ca8de821c9984395242baa694565956744bc5ec5f4b54e45482b65a92f1beb48af952c48c10c10e11fe9c81b6979dd11a608855a49515f10a1d46481b4b4ab659cb195346c3fc2ec69ab659ca9834a528aa1d4df1532dc70d6b62417668478899564ad95331297821627437c4f8db17c7516a1546d1522d24a9820b57740b51a6e190f64cb198d0cf1be3059f564bea72c28ac96d05a92f1beb496f35a57c54b120bb4bcad91b2de52c788a93423921d55f06da9656cd08d3abec485a8a31a552cc6932c28d08c915260bca046c6988a4c8c166454895046a5eb48a085d9412a697833c6da1e5f539615d50df1c209791b5a461d397044bc7f90f2d22de8bba6ad96b0f72964e55309d2a65fcb5abe6342965acafad24a857cb48ad95f614bb0b316e2ecdf0df334a57144fca196b6553d)
(br 158
(k 9 21 0x1892ee5acaf82366992f43c79836d4154c5ad5f5bc33ef69d50cb8ff46cd29d55054b1a51e257cbeac62de56495614067d6f37cb59a5505851a5382be836982664a515316f674be9636541d32beb399733ad08d0b722da2eeb195f6441126989b19319533e2beb6b4215f674c88da17e2826442122434c751171febb8bd982192979521be1892da57d9f15f2c6bd90a2cb3216d15f2248515f2da1d469992021cb333c5d90a0cf2159f1635eca91142cc2ce8d99f2f64292f2043fc69843c9b9d15042eed7b22a98a9ac6069a1e3fca996337d5f61421c2e4879b611721e27c5f10e6992a09b17e6f8b915f15f664bd98252aea0e310b3426fad243c6089b9c51373227148517d67595139754368a9034c9790ab481e646ad21ee5298265495065c979620b4902ee88a654768d0869ac650c3b44f8c157da5037d475a4d390f1312d2788ed32ab685a4978ff176428c8840afa6543e25049888a654852c455163027ce32a644cdf57c45c6d8c9296a194acc87f91709c9665a4609a657c950b588ba367182c8569531a4988c125e6f8599da54aea6682948b95f6144a8b7054ccaaea1462cd392be3f8c289942c51c3f9522b211344aba9525ec7988b96e57ced15f0f11da369826787182ea8796722e76a363ec7b8be8ad9892a69b91709f28e45c4a9827994310b2e49c9a6052ca98a99e6698769362b4af8588f31e2a192f6640a999ea389f17e3fd1b25e3dca95d445c57c859e2295393346b47b445cc4b6e62c3ecc4a5e34c624699e6c2826ed2ab25f46154b2be1372fac29a69c8cd09bab25f595384b5)
(k 9 17 0x19939664ce992310f3663bc8daa65bc58d433aa1ad3ad5f0224be9d65492315a7341632364bce6bca54baa2464ab220d99bea595f2d6ce85190f0bbb1212e61cb799b2ce6faa61670eb54cc19be32e76437c69b72d9abe4bd85075ade1373c47586d68427cec8778678c13424f8e8b4e62b3a1f456816a69d4b2be3688d84bbfeec8d28c5745cd0648b5314528758f10a51d64f8649a169d9d14b21e75457c879d6295cd25434c978d286f9a66cc27d5f04494627cef52c1de3154b2d646d3310f1be4bc78aa6c28c58d39cb336a58cbaee4bc9995308794b2942289998a3264ddad0d29f14dca5aee4bd9d6655909f99a144988174108cd2f2609bd2a45f4f08b20c52b6a0947286187282628f10b531aaf9472b69f85a854aa656cc69c15bc56c54ca094325e56d6f0cd4fc81714314878f12863523153f13f07157d6f13227e21e6b4cd92f664e2943305a50a092f54cad8ea8919b91e2a795f25e9f843ca792f58ca08cf867d5f7245052f4fc2d56f06d8bf5bca7867d5b2469fb7ac4b0a2864fd950a93426f4d28ac88d0879232f64ccc137aeab32286cab3a0bba3687869c2262c96e8797706d8c51531c66f85a912c28614d6b4e644eb57c33cc29930d371cb7ace18908795f1fee9b4248dad152b18624d0b5a97a82564312de97711b6446b4e49912ee59d4130e57c91a8e1122c651cb38c4baaa0834d672c6c89872be48d435d56d)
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

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2.result
