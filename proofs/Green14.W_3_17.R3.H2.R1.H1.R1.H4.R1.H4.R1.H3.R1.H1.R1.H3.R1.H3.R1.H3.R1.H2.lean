import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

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
    ClosedState 279 (0x400000030001100000000000000000000000000000000, 0x8002049c00e04000020408000000800000000000000) :=
(br 73
(br 123
(br 110
(br 151
(k 9 26 0x30e4fca99fa4290d0ae5b4b31524b8fb3241d44281872a650c852042b966584539926682a42849b05a4340e612adab1626c9f1666d8a730412a1d4c114e51804b10e25c5490a264b314664835982758214b588117c2041c41593e53cfd041b5e468a903f48525c2862f93e142b68a936cbb0a51522862a4c903e87e943294db15228c3ac54966238c38732ee2a44d94e16928ad7a9e6385c5450ea14529610e36c973f4bd8a932451854cfd1521423045b48536ccd14f0db28a54cfd14527e53c9b152638bb2ac77ccb8a718f286b994107d08519ad881e8cd7643162cdb52e67e85592eb182044b9fa1c44aad208d10a409d52e2081214d1071041aed97b6d45f10e1f485255452dc5a862d9328a76c9c8214688c7655631b71450b62644183e1fcab05a4b3272668990fd097136a18a93046bc5394f31cdb0a796e2ccbb45c2724d8b50b32a41412349890d14abd84697625c5a82d4632a48505a8be5186883f85b13226c3e8b99a220c8690a1567dca096a5b99e04b89551417d393040c11f4439a22724a9460f25a8418b526c1362d4d10878372dc950c58be26c9f2ec28ca71560612ec5186d14a2645a99e18210627c5282f8c12ecfd0a529c4d9b60a71067e83996e26c53cbb272639aa0b193918b30e688a92143887b2cc758758b18b320cdb94f31c43ca28ab36c0b643cb718713f2d2514b72cc2f62ddaf26262c868a92ac1522843a8b3184b49b660816e16c8792a1d4358a7304528b528cff)
(br 161
(k 8 17 0x6a86d98218e2d4b70304db7f4a308a0d51c2a99b3336d58d79b364c64ad23ae5acd79b358c3ae6da9614f32ebb8435775cc28c4c85b5ac366b98fb0b590e29c6386f66cc18a596369cdb1771360c714e785770fd18e4399291a7e1022d659cb99b653ca98b4821d234fcb71692968b8fe19218316e9f9177344189b1b62d252c48c9caeec593e10d2cc13f2e64a8852f65a4a28548cd10a584831632d2c582a49515cb316a18248ce32dc6d829c5298e48c1d4918c72dc718b528cff)
(k 9 17 0x16e04a97e344b751428ac593e16763cdb2a612a878a295d18935e59c549b69f8c69451922dc8ba9e2ce18736cbb15614a5f82da34cc499e638bf26428c52cab10f0452543a8879a65b4db30430e43c35e33d7331248d3f0ff09910acb8e896773d415741f6878cf54c234518cd1a2ac83fc4c9a95741fec38fb21e21eb992a18b1f65cc8d0fb2e64a9a2a282b27f98238468854cc715343c83316264752dd390c49a55741875756705ba1e4fcd4ae61a5664dcadaa29530ccb6e58c59c698e113e33c9fabaa08b48b72ce43d4f0b690f19e2dcfb14b62c63c6a4c796e5b470ace9c9aa1871412a6e78e7ae67096d34a16743cb996b2462d66a8cf14613621ebb8bb98953c31e6a5a521a5ac33a5f8a75dd730d69af27ad29ab14e505b317359cb7021e6790a354b70d53041826d8d519e48cd39773ec2d642b3ab6835e7357321e5b8fb0da16a6a8db3853f0a913620c504919732ce6bcb71733557b06d98543c5a97b19235419cd31c24e54b58410a2eea290d17339ea0ad652c1af5cc40ac61775acea97151469c5fa96c7862d4531e50422ed798f52c418db27c16d5ad452725840c1326cb9b65dc91a96878638fb16a2fc1d6519a70ae946156598c75acc90970b31061f48521a099504418ea1066a96e06d0aed78fb3842da668c11832d228cb982fad6ce8609bb1951826ccb1ad6d786cc4d94529663cc114b324fb36d3f0fb0e658c2f90d22ea989f8b703ecdb2ee54c8b8ba62c5a4a593f6bd9306da7e102a2ad61774fd6153cfd)
)
)
(br 126
(br 112
(k 7 16 0x31635a2d643d5d5dc614ae98953c28252c9aa1e33261d4f054d4b43c52d4f6140f313e334bf192142638ab1b427d8b0ab2a5770a5b0ab494a023c516dcb998b5dc6d88b93e24a1222eca519a2825a97e5981b6698a098e324a2a9e27ceb020945156598a314e2dc6a85a88b2fc32e3ecb59af2ac31e504b985fb6ed79e63683685187118f23c3e8853242825a4b194b334b31222c423c2ad0f055504c736d3f)
(br 139
(k 6 13 0xa18a5943284c112e0e7aee1c54b2fc14ea5b1e06d52d4f0b7156294ef05892e61c598450ea214548664a12941bc0c48aa4da96514ae9420e621c970b989b52cab0c4a96598d3304db)
(k 9 20 0x16929e5740bf0a727c478b952c9c94128a31ca18368c753cf334c18e2d445a9e27c3ccb18508d388f2cc4f8a305b246284b74fc778142a0ac63ec23c4f8a10810b906a58b204fb27e316edb5e0c9b164fc8f0d6bd966a5a5e1023bd530514ed96e1bc6388f4bcb08ef53cc93ac0db8c118e574bca46504b5aee6cd3f0ae8cd5a4be9410beaeea597e17ec3852ca2aeec78c4866a965054f38c1e64bd4f0bf1c63049915325e50d750aea9e0c919a5fa7e16b2e6bb93506697e26d3f2ac53d5325e3681227197e2e45d92f16e2c8574a0833a718a717e1bd2352c38d435dc12e2f88f16e29d2f09720c2dc9b0834fc9f02f8b703250d25d4f27e48cb90e20699e6a792f27e538a797e4589f8a28c128697897a9e2d448c9a9390923344e439a7e61ca797e15653c97936639aa2a62a44bca10ea055284644215411412859527a9f80d62cd0d27e5094a12e29e2ba6f54b08132a434550ca5082850d3322c4a55a46982cd630b59712946bdb35a40a72954b6142964f5af1de7586bd631025ac20c7585f1462cd730b30be1636bdab1730be9ea960be335690a33ec1acae91e3bc6cc4394e9f8b489e9696bc1a558c7794a25cab61c60c146a994b2d6439b3043966b182944bcb358c4391e11e77a1e3565a4538fb1dea79921362cc53c53c9e8a78a930aa58a5a7e296b4b121226bc6b13f0ea27d5d0c4a96b99420c290f53c3988793f30a439422d25992e1892d2978b19af27e65d0f2ac31e4d8b309294b434cc95d07135263c368b31d42ac1b41893e25ca52844bc5087a7d81f64bc489852841426145d5a45a4ab0cb94f20c478b343d4b26a5157d03489a95d1d41989f284d312f0fb63c0c42a93507b1d46f44b89f10e59b5e0b1ae69798f16621c8795615d14a0fc66835284da91e584c93045a452843cab30434c668a78d331ca707d95634c9b354db)
)
)
(br 134
(k 9 19 0x1a61f49a88d2ea254a19921f60955a5431a2214b096e17e344ff0368834fc5fa4a25e58cc48d3262584ac898aa64d43725ac64d53192a782ec6086d3ec2d65d99229c63a5e58d431732d61f6a19612b24d57b1592f653c9298916121e34ab49732dc2fc214fb26c5acbd97305196b4bcfb50d3f0cf1a54fca78d32a64c55d01721725acc95a52f50d750a18974bc9a95315334c5fa966a89e8bb81823346a9a6c98bf53cac92f14f0324c153cd350d690d51465ec624bd8254b719e3346a97b325694fc4fcc28ae99a5a426cd517233c50c5ad5d34d4101823256950c9a97b38c2a4d10c126a614bf17731e0b488abb97e35e63d671693261fcb0a9e5ecd352cf3043d4f031daf4bd432a60d79b74bccb8ff50cb58d319ea0ac61932d64bc92a9e4f4ac9530142609d734ca08c953c2a65ccc5a5ec985ac2194f324cb8d358c34d1713e3fd435a429eb4831658c4b9b74bc19226d8b102316b8a9eb4a864d418292a1ea581e66794f21e494d3574db14b1a20a7a965649a93d34ca09e613d2965f4c1584eb)
(k 9 20 0x19e7b43248d52cc69532865b40ab30427d432a643cc91fe059d892864d4d152c58450c9aa965a4c918e296679410c134cf325e2ee3461a2b19534bc4bcf31fe7585184a8249a234cc09e602b98952cf316eb09c29e83ed4329629629634d3d3cc7585b44d9d6978e1514050a6a879691f6296a19b62963ac5499e17614b2f66346d27a5f8a793f31ce11430cf234bd87d2e45a45a49c98d2fa919a21a65a45d834c2cc8d10e2864d53d3cd4b01a29eaee53c698ab13d1bd27a5dcb98fe2accf52c19e7d859ccf0aea5a7e7087184d54b2e66046399e6096a9284589f9312542144b8da12f2dc3ccbd8b712e5f8c934421eb5993312564a1a6a0bb98b52ca18da2ed251392c650ca7834a68d3f1b716a608cf5cc17231c608b75dc6b1350b5344970da087b9a469414e5450978d99934fcbd96350c14364d6953c9ca4ac68b582f65a5252eaa589c98b5ac52c70b0abb88794b61ca982e4a599e2fc878679b321e24644cd98b75ec70a822d6614c959c31243cb394124a34ab596e0b10b397e2c4c71b42548d3853f0c49255a45a50f1f63254f57458ca79872f60da34c0b234436a5e0aa5cd6b3ec87859d0f1f69c9415140bba465cd434fc8795930e5ecb194f4956d35438414b2b25057b2d66c48503a9a626d752c27981fe6756917b18e5a53f3cc25cef50c25c2d243d752c2214db1a29781992ba79af634c5491738c17e798a5344678699b61a62fc34b621b634d0f3041b63bc5ba1e31d390ef07796d2f61c233c6d9cd2d2aea7e4bc36c77a7a10ea7a1e50c304798b510f33c33c29e5ccf30ab33cb50db19e879c25a41e65aa860e13cd7b52c29e6785a4589b6609a616d4fcae99717b52c23c638c994b0bbbc69f9c659d4313f2725b8d319e91a4a0f22c44bca1ae22e4286a790f09fa86b98e12545a424aa79312ce6990f18e14b2825a53f19e708479310b933c4d96b5ed5d354cd)
)
)
)
(br 119
(br 126
(k 9 21 0x2d2a18a1175314132ba93d32456cf325c1e64691204653c63c10ace987224228c534c56c528a11770b91422a87514a6382fc5092e5d8d33240268b911e1f53f46cc92dc0b715211462a825ccc705e46b1423153f05098ebd8a30c58c55051b2fc2824e462ab653ca19a6798af90f0a11762345f8d356c5298666851834da70f68812d2a08d49694f55f09eabe54c64cd3a8a9785a45b8b130246d2f53c1162a42a53d2dc0b12146385b30e2a4b74bd3f324eb0a115b29e4e50f2360452c4538c334c9f85591b1a63ac43c7dc7da7e4bc60c9f9412d24bd4f31632e7592e1934bcc18b595f30a54cb495b13f25c28c6989753c8704c8ca23c671ad62c09728419867504eb186c389f8bf1f630c6989f95f3aca71852b68b98a13634c6187f29e25e46cc990f27e27e574b496153c4fcbf25c1529f8d30c33ac52853c7598a2142e62f8872fc7992ec385a51b1a6539926d8162a08a79b616943c5f986668d338c3265a5432f22d2c28c516e15f2a6758588a30da698bf0b49452950f30ce5)
(k 9 23 0x1d609fad64e599564978a1b5a176324758d3344193236979ad306a78d1b3a1fe5655b1b13324bd7511e152b586896e0fb162549e64e57d15b05cd3f36d1b064b0656c8b9771e61e62fcb7674ac8c189fab22ec5bad62ee36d395745e468999199352d685cca0a5e9cada09950427ea192f2361f44fc25c7593127e7d969061a866989fa1ece91a2d214f5a4d2a825d418a17e5892e0a78b11c42e98a236b591a1723448d8cf1f5450a0a5e564afa72be8a7870a7e2e49c843d3f1f654ca0b0627e1f69c94f5645f4a0aeaae9ca11b12f2a4798da2342c267419e38cbf46c8d0a0a5e43cba81aa8abe943394a5067a6250c61830d312fc2945dc4b8b73440ce7587f30cfb1532864e44e4c319e6990f4f453c6385f5771f657d3909c9a6a18a50a9abe7590f4d433c4fcbf054c286ba98e3ad934f429c8d324688f6833c5ccdb1692f2325834fcba9590649d6a98ba9594e55d0a795f2e69f8aca723256d06792f53d7d315250588a931431e4c4b493f2e47d169282186675311391a26297e16928c1346299e286619a612e2b63849f95346d0f0aea365a416e17346d7512417b4fdd558427e4a90a16e27e61c852eab49922622f6bb85ecf35a4af9a615d504af969045cf356cafa625f856ca9a3610b31ece88f0ca5f53943d3d13d16e14f2f257c5ba7e4f5690184832ea30e5ed5f31c61cbd8fe6c461ca995931657cbb85dc9e95f31c9faf66556932417b6753d05755f2d6648db4fca7a1e21e53cd3494cd)
)
(br 127
(br 110
(br 141
(k 9 19 0x59d430b552c152d89952ba9e8548cf17e16a284c52dc17e30d4b31a1935057b08d0ea25450c33467a7e5a82344a8f26296eb08618b312f29c50caf98e17d2ccc7ace2fc0c7254cd28a19a548669ca13d1f64a8751ca2a4c496a5b8618c72ce63c2d44a8cd15f31eb396e33850caf8e15844bd7b14d390bd9435dc9786d8bf286c7831454b622fc288638bf6256304e4c49422a4c70812fc2d4359430ea2245499a0b51e466895314b71742ba4fd393125842fd4b0a93b652c1f659d3f296b08a5b12b9829c5b16a2ac5b88731e17c7da8630c204448a914b286c48759772869cac651817e3994625c6382fc678db28c2be9c98e18a4b94a19e3146d82acbd8cf1469c98e50808a18459ca51ac4d98e067545294c7102598fb11718e32e9e835a966786396e548e21c2286728b304fcb31612ba384c527253ccd28a0199523347098a1f65aa960599523346d0fe4c4c5a7a67819e5142e8a7314a912e22e528a310f334db17b112254368811670f22cc59c7094b2044496a16e3145294614b60c5ecb3ab66697e1b651436ce11527590a0c228c5f88d1f607b06662c50d730a183d8716e44d8823148d14327e4e55f0ea4a8c99a55c462caf8b308d2555d07d90a145174952a4b719a52c50c9794b16a514c30a90e21d412e5487f18a2fc28ab3966d5852d855a421ca336cc1)
(br 151
(k 9 19 0xc317e1d614e30c43a96b08548c74e41b63e8a11522fc3ac36c7d1523ecc50638b319a52c7598a0c71f69fa160db31e1ea863a83a8c5234c10c50c5152538ab0be0350ea2f86d9ab14628ab49b70a34e4c73045a818a514c125c538d13ec23458c2d90b28cbf04d96931ceb1742c24e4c31d621c638a61426dc308b49b623429c29cc728c59c539f62c24e42d4c130c36c5194f3ac6709716730c5488715636e6949c89731c5f83686d8b33145f89518618a19c8d0a112a3a98238828c5f85f9af30c7592e2d250ca7939146638163234c328ca719317b3129cace3d828a28ca70a72a4c5050c5f1561ac9730458c9c97b2962ac398628a728cbf02d2514879826d92e29cb30b33ac85061daf1d69f838ad24e418712e3598e1f67593f21edb82cd9335610a29ec4ac61632d45499319a4e50f0fb9666ad3f20c4343ac5cd0f27e42853ceb18ec988688d28a29e11aa28f216a9f92e29e304cd1a528a254a131417e61d6362cb7)
(k 9 18 0xa31ca6789516731ca90a311a394548953345a8214858f214631d672b262857cb719a1f62e6d58a336c16a2ac538e375c29c718db12e7d86d8c36ad4b0c72962fd5b0d2b6a25ca5ab20c994b36c5a8bf16e31c97064d8d59c3ad4b6254f3042ac254a90671d62fc8d0f605f92e3db5614e25cfb14518e1f4794833163ac60c19e394aea46ac861cb09669ea7e1af1a24fc63a7a3345fabe0fe2d419e394b313e63ace5b8669830bd8b71ac2a55d186625670c328a50859d3f1867d9cd06198959cdb31616714e30d7b0b519a70a9619e31c4b8db17b62c5fac651a7214618a304a78cd1b628d692720a73042d25ccc505b05492e21ca3304db1662d259cd58538db2725198e2460e6af8a30e516a0348b67dcc99665a45590619a64cc52be28cc72dd3f0b392306b2ce6282e95930429ca331d7b0c10c14e433234569272ac9911773629e8608cd21475c639b62ee31210a305775a414ebbae651ac60a730459cb984f19a07f45cb38a3304db09b16a0e225c5396328cc352d43)
)
)
(br 114
(k 9 22 0x10225ccd2cea08668cf18a87a7e3ec11a1f4384cd07d9d54f46188d2d411233cc3a963ed452ec16a9f9230ae45cb18fb1fc5f4bb8c32823ec919d61d613f2f6b398556459cc2a822fc0514f4b517e2ce6b54157c57c759f65b850433c688cd234694c395f5757b0b73ac85017b674bf2343e8c4a7a3354b0e112330a65d672c64fd411932463ac9f9f651a721313146d85198e18e16e6943598a0473145490b2cc5399725c16e638a098636c14134a2353f5841b64fc9715631d5b31431c2fac98a93154543c161504c51a231cb50d118a3ac2ed3f0b936c2ed4f3ec21e28c5da8251460c53af605cd4128a53d690971165998558c9896e31cbf0d986d9a51464b88706d8c325c9f94e08525c53b12628c98b48c527e2a4a75ed4b4bc25c4e451a462d4af80e621a2c46698e9196e4bc518db0db3ed3f08f07192e0c75d49c9662144781a4973d65cca3505630a3019af3aee48ca330c1f62aca336d4b50c64c43c5493930c3149c8a92dc558bb1c210f52ccf0ad96952c9c9312fc64c4b818e30c5114b6243598a2cc52cad97e26cb1070b3a4482c43c98a4e4c28892d44e4c294a28a0cf2ee5a54b19d296a28da961504c52357d0a29bd2b257cb494310f52cc50289611e419e2ec792d4638a59222241d4db0791b6384a55f47d17216130c6797d0cf1b63e85b8db1765cb1a16e0952fc4d1860a2b3a254c317646860cc48fb2ce9f879c8d2fa69464d690f6a58ac8791872eeb4a8a0bf1b6714850ba5d5413142f26157d34a234a09522822fca5972ae8a58cf0bf19e5b8878c48b930c6d9521cf15b61cbf2ce3ece104896130c708c750d3d05197b314a198b0cb9a52f62242345b90a33a2e8bd8e15853f0a753c9ea1e27e10a75ca094f43cad863972af819e62a1ea5811e2cce112f29662ab62dcbf3351b)
(k 9 19 0xcf1f4468bf27a11a3ac5f9a205f98e2a4759e62ec18e2ed3f17e3ed2528631a58ca58bb1d631cd14340c73cd0d0eb24a6d8951c65c853d7d11a29624658c8797507f12e5f429d6921e5ed4b38c4fccf18e296758296a7a6a296a19b68698213d254ad94525e1d652c26c6794b18e3ad3d0a5a7aa29e61d62fcafa4a0b39a29f8fb15b564a79430ab5f40bf52c52d6146c31c5f9e62c2604a5a861d514ea586254b3aa2dcd115b3aa5f8c48eb19e1555f18e9c858d5f4953d187296a282be9c973286b697d27a9a9c20a34e49a9250af87555f18934ab4a7a5153f09e94e494eb09e987286c485892e5154b344624bf186718a194b17d5d436a30ce349450cfb14b2e6798a5a8a6096a27e12319e288b51526384fca2ab252c11a2d4f31f651497925344eb0434a1182a585a4c72965f84bcd88852ea3cc86a8257cae93524a27e50428c9743ceb05194a33cb48509452822a4d28928a95753f04b9464950f0be95d21a4b9827d9b60678eb28c2ceae98e1665db3a0c7176388856c45b94309f89f98e3acf30c750d0d1434d433c1f6e685d8fb2845aa7e5643ed43494e13142cc16120c4b8b54fcae94f272638bf29614b754639412ba5a45042fcf3296296a1a1a2be0956b4688284c717687a7e564a793d286929c230c0ab52ca19e658c2826c4b49c257d3d0a925c92828ca79424350f36c14b5a41822ad4b28d43091aee59c4185189752cf305596752c4fc878a59872fa384b69469c82d2bb8e12cea59e69e8156b197930e4b8c1857cb68b325c53a7e56457d3d29e878b196d272384af94f2fc1432f657d8f0972cd3f48d2538ccd)
)
)
(br 139
(br 121
(k 8 19 0x33a284389a65654b2d614556cbb96b61c3166acbba9661c8dace19a3f42fa5cd3d1872cea28c5809e9197e61c339975dc59cbb92e2ee61c8752c20c4da866988b0d324661c50491ab61c631543326638919131232fc8f6bc2fcb394318516a08513d3445196a2f63f4cd18b25c48c5a49197710e5a9a636c3f4be90d0fd18a2d44a9a61fa314db614bf52c2fc518db23c17e1fa6d8cd2eea58e309e967304708cd18a69a36c789a8fd2d218a4c4338b551418f14a5a4bb946708cd0be83f29c5f86b053b26ae862cf79a73f427d976242e435912698538449a61fcdb52c5745656931c5f4b68e105ace12fc62818aa5982699fa8da9e236236a085f85198a2e4a2a960bd99719a50c4b8a94354b3452f)
(br 113
(k 8 15 0xc715636d451454d431ebd9874f461cd78d79235ac59c66834c60ace6ea1e24618642d0f54c5e4374d79a62ee23c91a1eaf8af97d58d390a2a9e63c2d2a788f0cd0dd6c4488c8b1a5a46397757d631232d2bda8615f21e61c43caf98714354c679ba2be6bcc39933953921ab08c49a516e50c2faaf8db31e33c2dcb398929e2824e55f2fc27a618a098e2fd0f09e972234548674a194f12a4693d2c4679a6728399393842cc388a29870591022cc7297e17e31d831a72869e96e18e52857ca798e2cc57cb49826d85a82fc5a8db5055f14543cc30bf0b5aee9e99e6e8375410174dd2eeafa8615d17460a9e0c32da3855b2d650d3d3351b)
(br 112
(k 8 18 0x322a087155f4f42945a97e7e8db93928ca18af8afb7608f52c638a2a1ed38a594118a14a37a549ba27a2846ead22cd1b08f0fd1a353cc714ec982ec4a8c51693954b0374bf11e314bb1caa7b1210f17e7e85490a23c9a846cbf4f56b0236529caa5ac221e57c2a463863a7a6e8b34e42be6385d91ea182ec254cd18a509466d8b7026c509622ec284bf0b597e669fa5842844a9432ee64cc2a360853f4b704d97e1c46384194f2be1af2ce63d8b21e57d390b1abe5154301fd3d4e4bdac25b82fc5b86d0ea194c391213d30c5d8b710e36c669420b2204a196a7e9ba69829e17d4b17e142334514b534c56cbb87f33a1ad315452a614b31466a8287a3613d1baa59532c61062fa5b4bc96736cd782d5672a687a8a10f28c47836d1b1466bc30d0f52d9d4e4cf)
(br 114
(k 9 17 0xdd14e7e85c8c514318a539134bc3f8878c316e478a09632a650c9cabe0a719a8d8a594611e628bb0c52626386682ce4c88515230a5386b504c51124b84b844c7f13622626caf94a22626cc506289b53ca731c31ccd09729619a25e6394e618899766e88d8fd2b637410d0d62e8a59227e9351723157d0ad94b2c4be89229608e8d8be296b397e14f69c2ac588558a534a5fa360ab16223cc564c46c548c51bac486e8c516230c991412be3267eaea0bf5144d9355ac18aa5975584186588ab1521fc3985f11e18658c488c52fd2f146879b630a1a26e96924626c5f43a846cb91a22f84186145f27a236989722d248cd12dc2c45b98e1fa1865dc9896950c2d24c4db2fa8d87e813d1b2f69896e5384c8db10a4dabe6bc29c4c84a8970fe51433464cc785f36cab46c1b7172989851ba8d86eac65b88dad60c51baa287f16e7e83f54b5854f1231a946cb3846d692c62825145a9ba29e69cc397b27a515312465b8a30584668b5374919312dc58ca330c1628d8b936cbf0c51ba38a5a46e97718657cbd8acae654d1b0fd26a574ac9535ac2be326a7a625e47e9232dcb0a1e6981ba26ca916a0661246698a1ba14ec59321a654c514a597958c6197743c18a1fca2ac60a965cc4a9e6da3609912e33a514a352c29c5f89b19a2dc33abd9b116a1365054563c1ac5b8bf136d79a631e6bcdb4e42c6504b994b316628bf0c50acae659ca99862f6b1a1e2d2898b74bccf)
(k 9 22 0x4bcd786196d5145dcd795f50ca984bd452ba27caf9434f43145993d2fc25e50c8d96327252c751a3061a5e0ba6bd5f10f26ca798e52858ca799331ca594e04da5e1fca1073264ab10a0e626cc399735e57ca795229661cb30a115231cbb02243c9ba5286e98628c5d8374a58f2598af94b29c2cc5292e1360b3374a90821f4429561630d2a094f08712e2054b10f2c61a52ba329ad1a4c3ad22cc6e85a41a54b12e2ed0d294a133446c31ac294a14f4343889931c598869765f810a4b96626c2d2358b310d294a1156588294378ab43c26cb18c32e64d4af8c296953c46c6183a8c98bb6bc8f13513568c5492ea594218f12e8792f11e5985ccd18972842843d2fc1f4598450a11663a8bf374c10a595f05291eb186e21c6182a4638bb58c61ab62be43c529b91823754f0588b3142a595d1b953d850ada1e087b26b18dd92f56d412722c65cd43654284618a518229ca3314db1350c1136668a717e6143045198a18a29c264508c514330446d0f0fe618bf09b2ec2fcb51432962fc9f0990d60b22ba3043f9452853d19a434b702d2a19392824f4db16eaf8a5b5e559ba698b9)
)
)
)
)
(br 135
(br 117
(k 9 18 0x1460e12d4528c51663948f30c0a1384b514a3946299e11a2ba4f4978992c27289795f2c66e89795f0a9898abe9e83126a4d89797112a574ba8aea4a13453d353144fca993d0c52be97897932085514a9b6227ece94f18227e53d61374c909c95932244cdd26a394ce89cb1213f29e6eac2434315253841534bc8998a6796e15346c54d251c20c3674c98bb1664357701fa4a4e457c57d771868d88e17738ca306295f324588519ca0e5314cf4bc314608bb1a62cc618a369c2da978a293512f5b5530619ba3953d0c55048696e1632dc56cb093f2725dc470c50cf30ec4a5ed784bc8d8ba98a2964f469a4a2a630d353244bce51632be54c3e90d38426a628e536c18a574c91ca18a7090d2dc8f0618db19219230cdd46c2be648e54bc58c70a4a2f90e26a2945082dc9a9252cc2b8730d6197264519b64341466d8a921a6798a17628c5986288d30c54c5996e28a57ca993d0854bc5148db3a584c937414630cc51c633c5b8b33949703154528254cafa361ba9c92504f96a27a8694b15223621aba94b3142a68d9ca67854c5b93f2be4d539052cc530ea98c319e20d25384a7)
(br 113
(br 213
(k 8 18 0x29ec995b2be2be56d1b123216152678bf16630d770a994f2625dc679822c4a303345f9fa4948d90b53c53d6318633ca98a99b32c6c782b29f99e514618a79752729a8fd0a329e58cbaa16bb89f858c28453262d3856c9f94b5dd1b71c236d38be2625dd4f57c334a591317735e245930a791336c598c346c304304cf1920be2a464a1651b2e4b863535262514a0857d3f29634c7097b5845b430d5f26a3543745193521d390bc98f1aab695f0dd1aa2b6af90e8dace21a374a784b8a786e952163294cd1ca6d9230e52c41b63a8a516a2c256ca7953334c09c215f2a6479867e827c98a9e152b38e993127e2c264abe30c514cf46c57c38436d3d3229f9532b253c53d35494c7)
(k 9 20 0xc99af0c11923545891b34c1a62a4ab28c678549862cc30cb1858d8f0359632ea52dc75dc27d4f64c64c2d8bf17558c7b02d454b8e2fccf1fa29e52cb19b609885f5dd5f2c661a362c616a2c4a78c1192bb9464b858d8f08254b27a42cb091b1d50d518647bc65b46d0e12161ca2a48d98634c4b85a8c1142679060d521a2d4d30d53f42cd0b5d5770b518234d4f19c73424a6d8cf58c20c2625187b56c46c7eac62465d458cc32164786dcba9fa49460b5ebb9530ef8bd9fa3d8c12360bba7a4e57b2c247abe0c89b6584fd24a26a564c12462265a4c953cc715332618511b4c460b4e6dc34ec296966c2c248c8f272d1abe1b35ecb199319e48cdba7e296322a995f0a3366dbb1e538a282d5932f6162ae8698cd2baba9aa37a5d4a08a59825c5610cd0c12be30c599ba4d44d4669aa9c8a28c7abe28a52caf98601b1c26e8d51ca57cdb46d670858db0e11525ec858c124a3f460d5f5dc2d4638bf15917e575776cc2d6558c196b2ce6d8b6a461775ad0b53c31c538aea4a2ee69cd1ad6625634fc69ccb91312557535070ace2be2ba57d773669fa721915dc186c889fada674bd9692ba7e864cfd5d41fa9fac20d51c2574fd19e1a657cc29ca8d8aea72a08d79752ba59c21c6195f3669caa62ba2ba3951b12e3045488d8c15d41c25b5672a69ca8ac686e85aa7205999a304c31c236c4f82ee518992365088d966678ce2c659c2d6609251fa298334858cf2cc670c3166186bb830cdd2beb3a36050ace5dcc11925190e1824e44c90b19e163142608c90b199e5f94617e58c7b0b30b39b65dcc116a2fc3945f99e3251b25c7f)
)
(br 114
(k 9 20 0x2ee67a7e54c6194f0fb1b619e36d4b15d15d504ce90d2b65644d54b17316ea2aea2622249f8a515614f34a8698d16934a16e46aba1a66697eb59aa33a614a98bf1452b23749e95330c504e10a28a094558ca996e2264f4ad89729629d97029d9734e6754b0b70be29d4157c21cb595f4fc4f4234548b728a06698a3389e96ecb9662f63585f5dccf0529860972a4358c3169262588a331447825cb114a5f827e62b0e152cb843ace599b616216e4687d19710e61c514acace2cea586eabe2bea99862d22949f9c27da361970ce88f5dd4b30e54c29d5f30c55812ea598629e5b8c52fc30ce10a28c3282ba833a6bc4794a4d45b8b531c54a7a8589195b2ea54c2c4aea8a37437458a7a6984c85598a2a42ccc30a518a5f8588a317e17c598c325c1861f43998a2cd9700a08531e455b263e9366044b8bf21a23ca51462c42646e98a639b67e80d4349453f430218428d4b21c5382fc53a9654c59854cb11326292e0975dc98952618ab0b512e1532ccd51732fc628dd2dc2964fcb394e06910e428b51461562cc5381d9ba4349908d1322149131421a4f4b3021d452a652cdd156334c52a42ce5388d96a2ac0711228d89929c5a8a922662abe16b6dcaf88d85596657d7717758cb733c29411326497314bd8cd0c51061225996e6386e813f2cd5b2be29cb194a3545b84fcb311e29d590b350417733a59cb59876d429d7364d4531c2b2b49452c661a1601acb11462acc51122cc970b323c31e58c5992e5f8628bf61c2242e63997e2646188691319a2acd28a33143755f0a542cc736d2f)
(br 112
(k 9 17 0x1772966e96928cc315622c54828c4d8bf18a22c872ec152448ac9532ee57cc894f374b7062a6a3745f8a70a717e16a2ec8708719d29ca34943145f86cc8b19a27ca735444c418868b51ba4d4a29022b2458a92dc0874943ecdd18abb86e8a117e314b746ccf16709b56c6295f0d69391aa669672b29f828d6754c355410b3aa69a89c91b32259c62a8a63818a5849c98e139514b519a18e5d9aa05389b334c70f18b531c4f8832fcfd0e698e6b52508928261a161fa644ae96705f8dd05655d78d6b3546b4fd51433d350c7041ab20a91162548731eb39ba1ba56c478b157d3934c5ac388b198369c1465095b18ae3834ed79fa5845189fa4aa783d87118a53c47abe19a09b17e1c45090e0c35ac2f94f14c34e4fdaf156479fa0fb374638c528c3f56119122653cb99850a528a28cc514567453d7946c326322b99834fc4e5532b692b0e0c5334618dd0dd04711e71d3f0c511eaf98e3380ea2956932a14a6b49b1ba7e8cf14608f4fd2565c11e518bb17d29414a33c3d9426682948f5145ccad95d434624dd0428a90f628c20d4b17e6e94f17314660d3f13f5151b59cdb)
(br 125
(k 9 19 0x974bc3f44b88b14625415c9f354734238c129e314ae829e21c9513ea28a7a624e4d52dc57c18a9782152f38a69cce854ac2af84d9fa12a6a8a321c2d653d452a60c511c4bc5095228c870c51824d96e648518a91365381b323642c871e42f89f35418a979921aa28abb89b2dcb30176b9a5e46cae8d79972ce27d6b514af8b5ab21b718a59cb6a8aa986a80f221c97302d38a73f45d829cd53042a657cb3b4e8d85cd972ce32ebb946a5816e3047127cc28870951321e45a9669c9860fd11b1465853d26210e9c9860b5acea2953045a72ac9aa6982a4a713d5dc20411b18d7714e32654cbdace54a5e11b21c152438a52d46192e10e23617c6187621539028a57d2f21ca91365b8d508d8b3abe5ac9c8831aa4382389b2dcbb1392b24f48d9a667860cc329e2fc6786cd972a62fcb38a30be185182d3869da3312978548c159ca99861a73f45847b17e13e60c182c99fa51a9e4b85fb0e0a51a6b38549ba3542962cee38c19612d6a798a2ac6194615259c33859ce38c316753cc528c9721cdb)
(k 9 21 0x2e65b54536e978a297e334b09ad2be574a982ee599322a6db95f4f43269e9a652c6149c9452be53c5293f0473ee0bb54ca093f2b6478d696933660d4f64c2a456ca98be23cd994f14c18554cb69612ba504af93f29ee989faf26751b1612b65a4c89532eab581d43e8cd186508890609753146191e5183057530a604b4864c5cd5b71d392d61b564cb58c35040b1aa6fb9454bc2d64d93e0a10a1304b4aa656c8f16b2825cc5ad5b2fd870c995b21c64cad9c730e97b6e0a914a75ce5ac65ac6bcc382959330a47aa6575a7023ab623c5181bdc75cc20d830fbb265acc498315d312d3ac69f81ec8d9a758c398d189f9533146196123d5f0612a63741ec5f96b60c61ca995f5a4314a30b4b5e3759153cc705fa5e10e0c7295631861af644c19d7146a785d8a32362f84e4698bb21c9797e15b54c8f61c16b30656c8761c21ceb96b53c61b6e0c554ca796311216b6bc5f96314553cc70c194f31c51a7ed38ae2362be304ad91e5ac1845050d2f213f79cc182189b11cc505298a4798e338b1853d6932a628c30574d7b4eb188dabe14a324305ad53c6191e27a6e85a4a2ad60a296d0fd632d653da714f27a4fc9f26d9714f0f64bc29e8d92f20c4bcbf15f1af30c28aa98612be46d4f0c9b1e57cc18a28a323657d4f2e632a57cc317c6acc188727e2a6a799531431ea593f29e5f827aa59db14554c8718659b4e09f64c68cc197330c1623248da9e1af284c317c2e64bcc32cd9725cdb)
)
)
)
)
)
(br 151
(br 117
(k 8 19 0x5d97526c0b32145aad25ec3daa297b2c62c6a78aa15f6945491b4fc519fa0b31764087307d09728c54ca29635641023ea7e649ba2f63ed2503f985054cfb2be2c83f93f6148b24a374c902ec57374953140c554c5c9f658c5a8409ba72806b0cc5098a2e4db16e14f20c2d9530d297106b15226cfd6bd6316357c0fa25c4c942c381e90bc4b9427e98612e57cb73742722dcdd1525a85491b1822625b854d870508b358c193366a995b2eeed8508b91bd6927ed7856cb6a8261ca293f5ec0fad78d788f1af294a133aaf9fa0a609b0c21f5af15260961017b5e4c812e7e95f6bc98a9e6e8ad95312e5dcbda4a6481b56bc4b9927e8a918a7998e3121253443442e4af92e468a12d45b94503ec5a87d34454afa1532f67dada06d8a952d7d27e5b5253140a9122264c531a4f4b5394cf)
(br 121
(k 7 13 0x1fa2d49710ea583154b2f608592e9f97b17c4c48d93959c9297e1a728ac596d2b64fcb3831650c973f43146485f28ca736c21aa09730a08b33245a8bf14325c2b24fd93226b9939354c70868fd18e46cbf0c3a825ccdb0972f6a599a23652c9f90d05990d234a089b354cf0b99772f67d9691361775f44ba962fa30eb690b31228c3ec972f65f8d3879cc528c4b8d50a90ce8694e16d3262a4c931cd1)
(k 9 21 0x2ee25c9f9a72be0a24fcc48db9950c22bec68d60e62a45a4c53c64db5e0c22a4f18c507d31a1846b05db2a59b8e09f932a194518a2d2af94e12e334bf17327e05cd9336e398a91866e8970a132462803337563272d78c914527ec393623c272b193f2fcc70a2b0e18aaf84494625c9f8bf192539b60b98ad8ea6a4c716e6e9aa0618811aa50c9758c2e4538c52ce27230c5b8628c996718a538b325c29c59956a087e8891a22d45b8c50a51b630c6694e0f23124c9666e98e72825c62842d4f27a1b72dac195308334a1aa2b96d18b088a99a5326eea8a2be6bc30c518b698b514afb6e7dc515870d997736ace8c11aa30d675ec30e6aa726e96e10e1166a803a9ca629fa0e221cc28c39a5374a31523046a986538c952c177173186b3af65d89733c2fc0bb59c5099e6ea7e062ca78c33f46150d52c9713f33c1fa50c5498617c9f94e0b918a30d8b27e519b67d825c429392e45a895262234624bd8fd2be0b54f459ca995f234b730c5d84fcfd0a712e59cc32fc3f44698a0ce09528cbd8c11662f65489c8b330cb70b71664b825c169214bb0f219c2d8a3254b735409fae654c632a42a4970b50a92dc4b8b32eccf3742a40ba2a44c98a6e8ab02f95f62c326628c919a69d630b48a331464a9e2c657cc33f418a1852d2a595f27e53cfd25cbf0558bf29ccf0264538cd3745f98a67453c7f0d9b0e54c648bf2be5ac3026286b187624bcac67e86e8fd30cc709f9bab39b68d818a4b97e05dd63314b49ba2ec2c6a78bba7aaf86e95f5eccf04e4a2987264519ba2c4c70db42d13)
)
)
(br 103
(k 9 21 0x58c4c4a29232c669cbd94e1e638c48ceb34e638759a72dc2266a8a28eaa96038da569c973660c92f2d38fb64d9b2a68d83ac70a969285754b08b1793165b5450bea9648c75a6a3265750d6dc515c73ccb589a9251aa37458cbf13f2d2ac8c999a44cb701745ad7d314648dd1ad504db0a0a3618a7999a11b4fcdbab219b46cb08f344c236394db2b23744fcb1a82d398ea783ac574709f68d95b2962e65047d9590eb52cf31b333a5046389769c9183369e9593ad7b2c627e282c99350d519aa586e8c51a629c63834cd998925d9b0db2263ed531e68d86446da7e0a73cc6d8e11d61c63349752d250b4a365156b53d9705498119a34c7da362c63cc6bd2552c0dd2a4b69c63ecb08eb14b49497012ea096938d1b1e628a564899d63ecb703ad250c13cc6ea96514b194e192504918dd1ca3ac2366e8f321a354759253ec65c64c7d96124aa796325c34e52ceb16338ca70a097e2acb98eb2dd3f63c504759932ba4d43cc5fa8a1aa34c548314dd18235444c629ca8d9350e318a6cc19cf34954b14b0a317e18a5ed692821aa4f4bda96798a59ba394708629410b51caa59d61aa3047986a8e12f6a586e8e31824947984946d3853d0bb2fcfb4fd770574f30fe4954b18e5143541b4418b718a18a21cd53cc708504c519a3846e9b63941827d94b18d32e919c69face0973743744295d1f60e54c4db19a44c6ec29c18a3edd509cdd1911b9376cbad214e25db152d1b24a2e60c746cdb0fb38c9196310d23675a7eaf8c3)
(br 99
(k 9 24 0xa18326a294387c8766c2825acc3b364f8beb4e6d8ab16e0fd1ba32569226a9a361ba504708c9054c6e93e08f5f5a736c5b9833f4b09253ac5a4898d548c18724a9aa46282624cd96b30e3f4929435a45040d364cfd2bab4a8a0b4aba2a5452828d9e630e60c5f83026256365ccd97b0b719ab58d183146d8a33f46a97b06b3663156b3758742c1af58cbd96b0b72d2c38bf42ce3046cd48b73745a93960ceb0cd18130a68cd7ad65ec3f4a78e98cd35a60d5d302c38a798314321c5bb2e302574eb3cc29e60cdb086a9e36653cb5b2235e69cc38c996b53d833cc30e5ad9142c6442846e9b675a820394bf32e1ba324eb46cdb0d9b2e306f786499127a75819a6496b21c3ad3d71c27261c6d9c2314bf3cd730bf2ba159322b597b30e728644c195921ca795d05fa9e6a9e60f317ea79c60fd324eb48d3f02b2c9ad25745051b3cc514c89593ac8984344a8b50799392867199a204aea4609299a60d6916a6285f98327ab9886a822d2504fd23616632a5a4928bf31448cb9a866a860cb496b2b2799c2246384dd1ca2e6125324ac9e60fd325233ac3f46a8b72d62866c42fc7998ab4828c669ca2fc3945f8fd19a71a4685a7e1612d2c38b0b56d7aee32605f46aa6a919e6ae9ab0395455f51b0d5064d0d10d1aaae9e64e5412362861aa2e4ae9e63745dc668b91ca71a4618a18a708d51b639439ae69face03226b597282b496730a31238d3136d1b098a36624c19613ac4946e95d13d0ab39421c3757717e192b192305f963294e31ca2c66d9fa0c496a9e8cd1b69c8a18718b19b67e93930436cb38e53550b0e5366142c194332e23c6cc374c916e2c4e309626d1b09e96a3743f4b0992163374584c936ceb4fd5f)
(k 9 20 0x34e27c60c7e9e648c1b31c46487f38cd3abe39861c3d90b38cd1983246a79630d119a3844b8e31b61923055f2e62be25d231252361c25b42d66aa162ba9e24a3cdb359c5ac7193924a0a338c6e92e3665b48597b0608cd36e324fd09906935464838dab2966696616d39a3688327c6890b25cf35dc0e568c8f038472b0e306b39b68d92321621626c628c905a98a6682d4cd0b61ccfd13d10a0f47e8428730d646ccd122708354972ce6d9e6438a58a32461162c27d83f473116918b19467181c6d98c51923747310e26cc1a361b329e8d9b653812a6697e2d26dc6cd731cd61c570b994621a33569166628ac93d07f11a2549299a27a5a86294f19a5189709e9252d4868a93242d228d0d31a2545ec5199a18a20cb548cd107f0599aaa087294f2fc30ebb8bb906b486089299237429d6717eaf8648a316a3f43f5413cc2d23f40b3304728b52fc4a85b2b2bbb5619c2ee16cdd9aa2cd8d05a9923fa4658ce30c903f8bf5dca783f4dd0d51ca3f4570e512e41ad21ca1e46a89517e3f52328271a162ec2be564c50c52b24f45a8574c88a92c46bc6755f4f4fd15918ab085758327a929920c18b51525889515d494ac93d324f33acb7)
)
)
)
)
)
)
)
)
(br 52
(br 80
(br 102
(k 9 23 0xc31b6134c556c50cc12461e664437257cc0a7250c37abc8519c51fac0a96644db10f3fc1ee6da469281fe6cc71a1e3f4beb020db052db9494250dac0b7a39a15422be2504495914f44e41747f8cf5b4dd05199132a0db14aa585a470a96dc9957749ea4a19510f4f4639797353931a37495018a7094637d6909f9bec889f862cb998a1a63dc555a45d0f71fe5ec2ac619be1692de3dcf305d37d43037d690676054b4bc1e637d431529eaea2460f31865a4df0d32f62a4f752c1696e44bb02a78a5a7e2961fec09c292829462b4a63463c36e0d27e14a36c6181ee409b648c52d8f7642e61554b2b60db29cc50871bea193f32af0b3a33a58caf95b5d457cadafa1e16758d13d3764fc17b2eac59be5dc43a9654c36c7992553db90b98c736c6183cc6d8c6986ec8ca14a3746d98ad2ad27445a4b6864cdb31e5accaa7ac09fa31a0439c62ab3a3146f814334c5518ad28c58c524a0f75dc8b9b350c9f8a1a7a56d9d7c46941ee3f47f8e31e6a593f6e5813050d0bfb3a246bb9bd0ceb66d28ceb2a24a18b674db2465f54b06d96b494608fd60433a34a5a49f9fa6d97d5e45dc878bb9de5e49fab210d7641b632eacb02928d2af2a79531251fa5ac4098110f5646ea7a1791bace97d31a655390f30c50aa1ee6ed9d27a7ea82ae86e85cd0d2363bcc10b2296ba86f8c15742c43cc6d95630c438374609b629653d236e4174673f40708da87b0221eec81faa5bae57c9f94f21a10f3bcb697b2e6ac84fca7a1e7f843c3dcc09fa434228c536d236e42b2778e11b634c918b68e143c7650d14b11450c91b1ac8a4a07b8d33844b82047f8ef17e708c51e69f851246928dd255ad)
(br 110
(k 9 21 0xdb3f48d8438712160b5a7a504fd09ea1e8d9430869fa9798e3ac7f9860cd8388fd20cc721a1363f4971fe13c4f9866f86d87e90f30c6f9a60574869fa1c48d9b642c6f8368713fcc72ac37c26c26c991c21c4c70df34c30c0e130c6d2ba9c8f25985a43d0fd2824e411b4f5891fa3126b5390c64343d1812723f4795742c96e13123630c18eb69b62b2c29891b41ee3f4db1862dd5d3044e41b633c5d1be548792b26b4565a509f98937ca094b0c11816b436c7946c45c608794e55d033c8594e15d4e4c49866f82ad2f08322e6d9823681f627ca78868ea264c715d1560f8b0a7848d8ba5490e14127263a2e22e4fc2ec54a5e539b61816b436d0d2ba5b86d86d25e61836c61ad2744793f4c5061cc6b3a7541bb226cebe275500a114e4286c691b644a91cd1322d7009f103886184518a1b4df674564c10f7296694e29fa5f4caad25042e6ce97f31ae8abaa28628bb1c234a574a094507f86395374cc290d12421aa19a6050dd3754409851248d92e3aa70ca92bac483fc6196634a634c08d298d74c6e4bf9e1312ce8878f3aba58d8570c6061115931a5158f18d5053904c48d90d6241fd24643543624a9272c68ba5b8258614a19766d8ab1fe0670f65d8598c312f654898f725c698c52dc18a7f838c7b07b12e5142d8d615cb72a47105b90f36c6192f0d316e718639d61b67b88790b22c9925425c5d8792720f26f58507a2726f4c48b23f4408634991fa1fa31479434a5)
(br 112
(k 7 13 0x504698750550ea494c30c8baa194ae99d2fc0de2fa5ad250beabe62c2c96b194bf06d30c2d2448eb10d2821524fcbbada4f4c7036ab62dcbb85b86da5e5f4eb26a618ea26a1a55049a98e3e9fa05531c6984fc7597e36c69a4a4a8ce9433022ba1543d8df1c4312154dca1a39a4e4bcaba17d575bd1769285a4e8abaa28bc95f4d4c5)
(br 88
(k 7 15 0x8799e56c9f9be2ce2dcdb091a9669aba2ea17911b564b59391790259d5754509286d34c9530a18927230cdf24a60435634cdf2623ec91aba9a83ec77891b7a9a89aa8ab688b8730731363689f0db1390e63cc2987f1be3698e18e7789f95b22e2948b02782b91737c63831cdf106778da51879823c3f9b6638a311606390626cdb1b4eb0db1be22e43d231ad0c710e779d6699fa16329e574a098e52c3cc878fb34c5d4a18fd3ad0d)
(br 98
(br 103
(k 7 13 0xa310e6d95916e06d36cac8b75a4625395742b25e45a4a78eb1695dcb3abaa59395f44fd6d0c09752ce5e55d09cbaab69520f32ba989591ad12f2be694b19be9f9412ea8686e4acafa11b16ece82e6ce8ce8da8d9820cbb4a7c4e8ab2b58ce9794e55d2da17984433a2eada574a09d12a545)
(br 105
(k 7 16 0x59c5ac9a959304f30434df1de3f4434a293926a6385f89b0cb9de31c859468b9826d87798605a4a19754345754536c4590e16936c8b93e3124c82654542c798514db3bd310b49e617e53c46828ca794e2fc4c9fa30c4fa2e29e8792548c5dc4390f0ae86d3f49290f36c9194f18e3cceb)
(k 9 21 0x4429195b43c5282a4b18b19828787b21c9786b45921a2946096e27e2949194e10b2c63694114b14b2c65185e5632ed2305d8a352ca2943304434a545c4d428652c3126f54b262504a32262fd170bf06251752c989412d23d8878bf30487086a8252ca736c1e4ac82b28b811e36a2e5188d52ca0ab617e505312d2618af93521a1b629e4c50d2ba8784344fad2a096e6f82a45e4605631b4264a543c5f8a095329e50c5e4b4a7e3725056748c3045f94114a8d82ba624a313e35a514b6a622dc2a658c869b66084349a9b652a1e08694a4c42948dad26da826f84e55d06f821c4d96336d5d5e4b689f953614fd26a8598e262514608146be8da4354b1c52eaa09253fc06d1cc418a530a4d4549fe2644343d8c12dc16e1b4df2960fd31c538a30bf18529c7b4fc4341894345537ca506253f28619b53ca316e63a4613f28a26458c7fa1a639826d8c33ec17959c5b8a31692825b4bc834abc9694fca0a9e63836a5e19d30aa59432828b9fa2de52c7fa6a048d43282b79752ba6394b43429c5b8c706d96725e5653f2a61693049f8a90daa1939193494fb26a0db0da5189f11a1fa234bd94a1fe9f88698210eb4a96030cfd5a4e8a1a2a43f55d504df3cc4d414a5391726a504f305655b2628b98730c564565352dc514c48ad8c10c1272a28b48c14955d0c30c32825184e54529c928da2ba5a42c8ae8a91b92de164ae90e2e82f2608df27e368596b4fd36c3cc7e86d14a639de14e3fc548b713f1de43c52d0d1fe1461466f92365c1ad164c09fa2542866fa1a5b8928dc89cb0a7e8c2aba0aea96504df434a736c15f4fc9c90d1890b49433f5cf272918868a90da614be95d504db28a141434ff31ceb)
)
)
(k 9 19 0x2f66f98d4d4ea8c48d314375430237c734aeb122d2ce8ba6941f64c4aeb1242ac0a7a2a8c09ad49445c2a42bf00b4a1295d19458c308b5ade246635431d54fc1c637ce6b4aa5826a4d8dc91a0f76e46e425155d506f8f31c654d310f71fe3cd3527e50d8d17427edc85bcb4a624fcc0b1a4d4a5bca0878aad29e12fa61450c50d8b262c49d11fd6053d2950d0ab027a7a21cc316e53c6e4ae84f4a2a1e52c56d4f4d43725e4b493f2dc4ba4a12e3281e55e4c084a5d47e53d2a4052d7529ed6b726957927a9a8ea145236574844e89693b25e47531c5f8da07f31c30a1b50f20d34a675174d40944f4a7a1e1810948bac6302a5a1a529b614329e52c25cb995d15d5a52528a2ba1343510d13d4d4ae8ca2da4f4a595d3125a4750dc9a552cbe8a595348c2c69a93d2863026754b434a536cf709f9523ec3688b0a19ee45c1c64fc9713e28d4b13f2fc7d9b630c53c5181521b4db4fcfb17e639e60a952c61804aa594328a5742e952754d68be85e5ad1f42a8650ba9a9851ad0ea1746d135294db18e7784fcb795f2a653c8684f4a99ad21a5a45d9eea58b710d2fcdb3ac4d47582864f86d3dc4d4bf1de7990b1352dc070cdb4d5812d25752509a5b47534cfd)
)
)
)
)
)
(br 110
(br 96
(k 9 16 0xa9846a8a2ba54ca18d10b3435692be1435ec5c4aea8a7b822c868768785f8bd887a8a264f734c1595a4b19a26145490d38c10d0d65b89743c2d25b8236a1ad22e22a54545c2ec16643952879c614329ed2987296604b8827c3b0ca25c71a1e3625c4aea8a7b80fa1cc598bb2a44d96e09b13e1d9ee286868653acdb022c5d0de2a4df0df09f1560d62aca920c9186885b28a22c732dc5985b8632fc514d306f29e5649182d64c48d1f648ca913f14e6896e43ce30548b321e45c4b9c66da1614316638cd130a3ec1c6c78fb2a438c970b309b1162cc538a9246a1b1619aaf85998a0a71ee2fc5b82a4b717e468628fe272bfaf60df0da979f628656431653cdf4bc5f86fa96b48ac8a93625c5452ac28643caf92e2fc858c51360a2afe2cc4d90e2ac258fb2a4db059b162866d8c51891695147d92329e4e4a5aba14327e628f7316988a290f25c9f3fc4fc34453a5e36cac85f85a4a59be2fd2f1ee0378e362d4327e25cd111736c36db116c1566f89906f2b248ca709b3dc6d18513927e5b95f15329634c91854cb32dcac8d129c372564b323418a29d0d2b26c4b893287880498ae2174ae959514d5)
(br 98
(k 8 16 0x8b8df14314327e42d6921e3f41b69f9392a650c27e6fab27285158705e7596e0899165b97621a1d634c5d9b61b67f88d0d307da7e52cdf33c1f643cdf0b091b21e6f99e45c8b29c0db1f68d88b0670a71241787f8ae7586d99a1d65d96e354950bf12a087843d0b5c48b2dc538879452cc21e678d5434df06f8fb1413027e89f8fb1fc8796e0cf5ec4fcfd2ace5057cc390f0c29ca61d3f1acb717e29ceb2643885151b07d94e3ad2f0e545c0630a626cfd0571768d90e87859d0f17e6d4ae93e0b58ba1bcdf1893624bc22cdf15c3690d33c21e29ca2a3633c4f9fe1fe22e34ccf1fa22cab2a421eb9827d0f2dc8d8978539b65d82861ac898572542fc899161fc3fc3994e5b8bb3ace1)
(br 93
(k 9 19 0x6b15f26c418a707b9362b24b8c58972dccf0fb1362cc5394342c27c5f9670fe1bc539c203f4538e67b8419be20471871b4e06643c25e419be44c69a165b87d9850ce2345b43781cb1620d6b0af80d2da3e838cf725e538b185b20cb71892863ecb38793722bed89027083dcdf0599022dd2f17716e8d88b8f725e7145156b0f71bc9c8bba362dd8b18f16e48d5f33c5bc7590f2da15d43c3e87b94f29cfd07b93f29c59a7216e0a794e7e9eea189f8b387d1668785f9433f453a361fa4f52f0bf25e1f49f07194e3ac8791b034db2a438cdc9450ce28a4d8378b72be4b9aa22433c33cdb08a2cc1f654cb88e343c7595239414e67571372408ee83109791b36d7113e19e728419a703ac7d2dc8b8b31ee27cdb18918937c7da1602f8fa5144d8ae67952067a96504a29523125a4c0a7a38820c3e85b33c57cdb1aa1ca858f21b657c0b3615692c29e903068af8e50bf19e2cca90e2166394b89024694a0ae8ae9fa33c719124f85b89f94f36cdc94e2cc204ab0718fd5c41666791b16e7294a6688793925e0e32d25b8b9815ceb01a07ca28e32dca90b7334db06d9528d836c2d8471f6334b727c36cab08796e27c558d342c27e5b90f17e0a79432de688a788743cb714e7d85ad4514e26cf701eea193f16ca28c7a1e1ee4596e2fc7935495)
(br 89
(k 9 20 0x36e37c514b38e6294548a2820cdf694c497e1592a6879432d2668418951452a4d3069a8a1d4539320a55a44c9c60b72643f8e50eb0409d638cb71674bc8b9525b43dc4e50f34c1c6548971a66885a4b72861ee50ca5334db012471a728797b48c2dc1ca434a98e31564fcb737c1411ca2496e21c9b1312ba3eca59ee1be43cd30c89b15c5450db11727e3dc6d96e22c1ee5152f036a7a52d1b06e54121e366a58826f9022828689c91b2f621e5dd4b27e514e32a41be5484c8835ecb488d8df204718b487f21e7294a0c58a70d6408b736e2a45288337c7284934462c3686f93e1e45381b65b9025299a67822e4bc5bae61bc7195214127e5146448797b46ca901b4c59529e8f72b26f99e2542c220d3f28227ebd85748d4e43945a4d8902a1840ada668368db13f584ae9592f61b65b5450a515248d4308128648c9796b0e631e2fca909fad633cb090606fad2a195d62cb7344ff071a7e0db17e7f85b867282728730bf25d2f28634d0b04e499262878db98b18b26c538831171a650c575592d64c8790992b21e4a537cd5)
(br 95
(k 9 19 0x2ee46c0f71d6b096e216bf867a3637d3f1734bc1fe2dca922e564b6a7211630a5495d171294b48294812e266a821322b2ae8e3514614b68ac9892c20ff3ac6fabe9e87e8e11fe4bc6fa963c2264ae8de94a5a43f4cd5041912e2548d1102468c8adaa2838d1714b28253ccf0b73847f8a294b0d319a295171c23dcfd1a50a912eb18b19770e6758c494128a8990b19a2ad2f16d1872bec0941402296575893b29c8d51658b04bb02764c48c29fa2962c6858ab0573ad2f1aa0e31a60ff234832a44b89b1aa1d62163447590652842c679524c8ac93936c282bbabe1521caa084bc8b9523ac216504b71aa6f8970711be7291ac5834c718ab265ad0234ab12e34cb71fa668d6d784fc878a72a429421cc79452a441ae60fd2945b89712a72887a4618743ca5848d3f1ee1fea59456ec51446d4b63ce306d9172646a85754129e1fa36d452dc22ea294b46cd306ac719525ec459fa3544f49fa5e071973264529fa4b8d342c28a50434c71a165b84c8a5354df59c37c3847b8d525e37d3f07b9fa5846fa8207b0e569cb08df3f42ac7f90f4bd4b4340e32266795225438ca51563ac9783ad1b24638cff21610d1521632fe548e31028596e10b2a44090d294df0d335531)
(k 9 25 0x33c6d8811be29422ea28898db43c388878db07d51421c7133c57c6d8fe3f40d638c8321e57c6992f03fcfb4f49f94312f27e50d630d292350c8793f5ecae8b993d0fb6d44bca1b2219eb8a8a54811c419be57c6d4a295d2a49f07d9be4d85142d96138c6992e688891450db1fe3948591309fb3a5a412e5c4f7152a2a860859234fd0f1a6b09a24a87d87f0b604f489ad227a87b120a44b9a21e4409be28a43c43ca29065484fd6902e9a241854d2f27a879ca19e38c4b8549ee1587188b0e520c86bf2050c5a53d37cb09a21e41e4e509e9a25491a262504a18f74358b13d22625e44d6907fa7a44d0f57c2042050f10f2a4834e521a6d8fd2942b2234719a212412e8683ec9f8b612429c52a8a43cd11126f827e4b8f27e8d310f09226c51445d7b2be2b253c98a1e6992a6a85744493e394528cf06b1fa394408528970e644827e3e89c8d64350f14e44c9536c37c899160ae91b45c4a8cf2244087b96f23637d430892ba3953934c3dcb48b49c220cab3341ac5ec4494521e29c0d629cdb10e7ea2e0830c28b96b3dc5c4728a937c106224df2b258487a1619d394d68831121a61f437c6991625e44c9e952bd81248b1b639486886a7e878b88a9514cf2641b6204b09ee44c4c8893acb7)
)
)
)
)
)
(br 160
(k 9 21 0x5844fc5fb4a2c4ae96903cc3ace11b45b96d6740dd8bf25e52c6b785a530a296ce97303fc6f86b25ed2a96dc971070afe5ac5b94306f88b29c5b852db5694bbb3ab4a1a13f6b4f2836c5bb5aec828c9f9be7650d38a1f943571272ae98a16721a27e754b0952574bf15d14e434d313622e0b73ec1527d8ab21e2dd3f2b61711acb995d064c47ac68b90f28c1ecbb48cdb12f16e27e56c5b9be798ef0244478991365f9b675821a1b4b895d45d231be3bc759a6629fa4f4584ce84fcb19620c51e59d2c2b88451020df1c23dda503f54f05f9be2553f0a352da56e46e59d1f15c487450dad0b325c4086d82fc8937c408b99c21c2bbb3ab4858b228683144483a0878f26d8e11f43dcca98b5c42fe3cc7ebc20df225d92e27150d5741693bc2fd0d22458881056cafb3a5acdf1e63bc5adbd5753d33437cb894a03d4f46bc779fa13121a50dd91fa6286299a1fa19e9e83723c895272da9313144c833d3d27254817e1e4954f4cd69414314adc9a515217e66a7a6b4aeaea2ba6e498b2a2d20b70bf765694f4d68ec8a96f43155d272c2829e104c583458cb3b2a02a56336cbf0979852a4de99e9e88d07916237ccd6c42541de754cf0a92fcd28d294a3353d11a0bf3aa6f8879d54bd0d644e5)
(br 200
(k 9 21 0x45cb7891859a960143cad219e46ceb0d50fb3fd431431aa56db10d514a345350698911644d4a19a2a28688a92867083524a06fa1e3dc7f8529b69a93f1ca50c1754d4a19a2588758b121e548ab1c21693449a90f0d51be3853f2dc1435a4b71c32c452cf717543cd302a470ac25a47d8729691d6afa7e564cf070b4a264c0837ceb57c3dc3ad5f1732be3fc6d9c2a593117524a2c470a6a564bf4343ec6d80e343db72be9f8b7a868685cc87a8a9a8c0a4ab6826a6d8ff12a5f8694c496638c2bec49a52fca599e046cdb2fc3d0b721e52ccf2a42dc1a5774ba9892dc2909b0df3bc6743ec6fabe5b94339437c7983ec5f85f94b1e6d2a1a1b4a50ff2864a8a20f32fc5b879ad2469a24953d03550d24a3bcb6a1e2c25b5230558d52c2878bf57c1a61dd5a4db344708cf0ef1b6385ad0ac87911a8d9ca1c286a961232d292870a1aa983bd0f246091b5a19c679694954b2daa78718ff086a2e3bcd31171fe9187f0d32465183dd235ad4308d06fabe5b4394ef2fc0d121a6f8f72dcb686d9d53bd0f4f4cd)
(br 180
(br 158
(k 8 15 0x7f0e32265888d845c5b9fa27e37c7dabe58857d172242c49136c7f97e1de0b710e598e343c2dc57d772fccf12a11a3f4434728728b124a718719fa1fa77a1e15d2244a8811ca3bcbf3343c26f9750b710b2cce5057cec9a52dcc49be5d50d0ef2ea294c4a4a1592be3126d9be1e6758858ac8a53cc7f8ef2ea668624cf0b73fce50a53129297e3c265c79925286a582c4af943395b109740a624d28598bf0a512e589ca254fb3441f61b650c5fabe2862fd2f22e1b6a582be6d8a516e6fa1e8682b6d2859b6208f0a4bf34455857cbf0b743d0d334c1)
(br 162
(k 7 13 0x5ccc502fcc13142c8e101fe2dde13157328668b5a2043043c26883a0ba4a86f8fa2b25dc4c46a97964c2b2bb83fd771be4fc3fd873cd9d0791c21b4458bc9f616e3550f5fc21e2dd9d0ff6d4d29775acc55745281f41f41b4c516e33ab5aba204b8962294fd)
(k 9 20 0x52cc5a052b250cd10629b9564294688918ff1be62a964c418aa592f50ce50bf1a62ac2947091a1e417e979433143147d077a864bc9515b2be37c22e6f8c50db1fe3bd2f52c1fe918779a6a1b3a14332a6e4d105ba86b883bc97a8656cac94b6740d350d95069a8653db1102dea4a6689786f8629312bed69933124946d9130c49be3cc182315931e67da5ea795b0bf18509735418acbb3a9f8d35641e633ca78c54bc918d321ea982cd171fe12e0ab34c7095945c9fb3a1fe37dbb04d86a9c257cbf1772cc2fc7f8db1be628c78ff1b660a5e12f45c394878c51e64bd972be1a6bbaea0c514a3446090f65cbba4aa58304669e638c1be609fe314182a58b709f99a688a31ca1823cceb1aa36c2cd1748c1fe2dc6f828c539fe759773145285bcb7344029d3165c4b9b737c68a5e38c6d9827d879857ca796e2ea52c6d9821aa2dcb589f2cd1734d43434136565171de32e46c6cd2557c3fcc98d50ac98a3551b24abb84a85ccc0a0111a7651b19d5acc498a3445ac062be2acb3abf95b0c51591b5850f316ebc9aa1b51be3ccbc9aa668bb9591a51c26757f0878fb34ad98e15acc4a1a0c19812f2628a5b2eda9890ad8778df334bc98adea4a9f848cd51be0db21cf306d4d6b266a9c519aa59890df22e19abf989434296c098531292a9e2bea9853ce51e61aac195322698aba15d1c25f82fc77a7e54cb7008f2dd3f2966d8394c2a7e67436d4b384bf2860e31dea59a62e212e72822ed69ca574369122e22ec7d3540a752c5b9232d6ae8810718ef1f440ae2669622344fca981750d0f21ca1b4b12fc1f6174e511a5d81be38cbf224cd2941be2fc870979b653836c5f88b0f621e9189f8da539771ca5881e6918eb2ee1b530ad68cd53c36d5f15643d3f2a65b871314fd)
)
)
(br 210
(br 60
(k 8 20 0x11a0bc931179314ac9b16744c91a728bab5a254b689783acce9613153f09f8df1a662a860eb0cc458e552d0d26a14b33d3d0db02dc4787348c5f91b36c16e4bcdb3ac6985f89913f2dc699be629fa1089bd2da584bc9fa5f8cf0586112fd0d09f8b0a96869452ba628729a613f3ec6994b0fa4a9c20822fc5ac5b9233143dc5e50d2c2674a292a6f4d5037d793025fa0d12310d0cf1be599bd33a6a8bb1f4a509f85b48caf94b27a0df314fd14a6c4cd)
(br 50
(k 7 14 0x564b88344f71be36c989aa11a24487a6aae89503dd3f3044bcb0a9612f1aa9f8718d54c49a8faa0125ea588250c76448c408ecac25c4c0a96402dcaea09f9466a92a8680e10fe28d612f29f831444946a5943434cd0b59352b65f8b88413542ac758d53143844099a7e8868812ba0c49e11d6604db1e6869822a53d)
(br 30
(k 7 14 0x12233d0d1761f41d63bc8d0df1b634d0d0ef3f4c50628628a24c9ca0e511a629c20a799e21e17e4589112f2dc8d1ad29d0d02ac8d434c51de36cc10ff08219e0cf4fc9794b804c114e3f413927e5f883674869ca548728fd29410f624b08db3053d)
(br 20
(k 7 15 0x2966084bd792c2345ad05e5c5372a5aea2950d06b4c118a869595b421e52cd11220af96ef08f33053d012e718f758452d79434228591ca1c65ec859b9344cd0a5181334629fa14514a564da96d1891e136a9ea1113d6e4fa971434d10d114a728d68728d1564c516136266868810657d3f25e372a5c02179804b0b5a8686a90d1d621a51477b5a628678f310f6053d1b12ba669820094a53ea5c44f4fab72869a227a3f4cd2048d)
(k 9 20 0x950e1182bc9713547280c51fe4a84bb5a87a7e0df43c728ff4c43063953f48c69817f2fcd51a2385634d435624638ca33546883798a3fc2fce11caa586087b8b71e66987f91748d434343140b09c63cc70b5a9f943434acada2945c41c238d0f2460a33fc52a96868e52b22f204bac25ad0f19e868c09caa785ed6b156a199a0cf10f2966894a0b40b743cb999e3ccc1074c86ac26e4c087299e3050f0df1deaf8ae95666a7a1161aa104c51ca38421a574893342dca527a7e821e7b95f26227e3cd2f1231fea584887b94b166389aa3850d0d12baa28fd0d895d344b88315d913f2968059d3949a840268b3a4c416b574df314d50306012c29f93126a2c27d470a9650d0d0d50c55c4dc83dcc09614fca1a1a48d6d0e11aa7e88228a2960c14fca194b5841c2354384d9a9644d61372ec8804bca7e98a1a0c55c43729f9434349cadad683146a93f29e5e5b511b25e2d6a2961674d696d5646c427e708b33146a8fd2da6682c6718b09d6678c49e61d60eb6dc5758b624799b934421e294a58f3344ae99a3f53d23404daf25c4d55744fc9a94b1610f312e3acec98214e688e518a4c5ad04a0b31e63ac698e51a2a58b75d41ca34c7b9aa1ca3ac699c24aa1a2940708e343cafa7e1c235452a9615625d434347299a0878cf30443c6cd8929668a1a0b72b2604678c143ca582095666a7a1de3949e8a51c2334fd0d89a25c41666082dcc134470a1a4d414521e68b3a16b5747098a2e2b6859931434d50f09b1262ce90d3947e8a2818ab0bb23ba609314343456d1fad68688764a59ad3446082970e982208e14347e84a0c51a2ae876469b3a728a535a5b5590b7166314708d51fa5b4cd0c49e633c3ac62c8bb126e4799a21e6204ae99a3f53d23415)
)
)
)
)
(br 60
(k 7 18 0x8d9665747298a3340246a190f6c59d3941fe37d9d2da9a98ade8d88fd2a49881be9a90d1c2628fd0d45282dc33cc512e205bd0a2514928d52620c5152c08549d587434c62a4a67452d751aa8686a8fa09a9be5147088d21a628c290d3556d06d8b72fc2964bc351bd0539b61aa7e34ce10fa2346a850dad0b73ac6f90d314fd0fd11a5282fccf0fa25452a7a21a5b41e627e7092a234628a20970fa4f4e56f47e8a5335b9)
(k 9 24 0x1897543e898b02494326db8df0c1604494c284bb02a5859e1d5bcbaa1a24ade9450eb1aa1d6629fa16d3445ecbaa1a3f4cd10d4f43f46dc9f81fe598df7649f8458da6287f8ad99337c3cceb36a1823acef14b355351fa2a466834c4bc5fa7ead8628d319aa19cace86a95b2863053127a1aa67436a6a87993948d5d1022a41e63ac2e8d567452db54d45282b657ca5a7e50c6f462a7230652e0167452db53940e1314da94b394cd0e519a7e8246aec026750d5e429610f1ee52d5d35497943272087aba5edb34d59d3ca041674fd09cb7ab689190f434d88c58fd4f5891d51fa35486ac235a2963acda979312868a914a3947e8cd1893858104caba4f42650d0daaf2264869ca2944087299a26a5b4c08cd3055913928a50c7786a88126a2a4688ac9873942865653f4349e8fd3ec1aa434c11c239421a608e11ca1ca6688221a3f435092a7e4f44f5bd12527ad89a213551456d4f1ca434669393150f1bd0acbe29c8ac88128a33a3f5355e407e8c51de5bcf3675350cd3fdb11bd1ca4947e93d62421a608e16054b08687193d29e54ccf22e604b71d724a6746693d2943945290d2da29666868a7a7f8988628e51a27f8ce9313553557db91451de30207b9a26a9813f233a7288599a3848309799a2a4708e562c4fc37c75b063722fce10e144c56ca9a5e334c50989aa584c08a92650f10d1ca33c418a51aa0728da62d9d27a2ba869a2161354991452ba28a43472a5e16e1d66e5452a650d832b2629f60728a526ab197b6e4585812e227ad88b7b3a5755f19d19a19d4fc434b18ceaba6a8fd286bc86a8cd564b098148e0902ce3fc9cb3a5653528a6289ca012b27295d0c4b3a2b2eaa1a0947e8729712ba3f4cd7d48d)
)
)
)
)
)
)
)
(br 45
(br 66
(br 110
(br 109
(br 123
(k 8 19 0x8128cb70c48b21143e81562c96e1c4614791fa19130a2c9c252858ca58a316e114a11740248be294fd1c20be67486a86509025d83ac750ba0ca8be21cb70d9842599fa14c5185156f29e2ed4334c3f43f48114e14e7082ac5381089f2ccfd284cd04e4a328a5b8eb19a688124d107f16616f2ba5b99a34c558a320450c3908a0d7943334758a12dce12541f44a8254a296e6896d0e23f4698ab3541025181065b8e650c438cf34c6a93203786b284418c78a50a327e3ac9f17316f4bc9f8a325cb3097146559fa10e2a64f89795628ce10b3ae614228c8113f5ac25c4f8bf96f13e3fc51a82294b350cc90ab10f1d6514558a12ba1d44c90d2dc3884e5532ba31ea294f34c52c2dc5989913e7594550cc1)
(k 9 20 0x28a28ca7858c6f3ac858fb4bc5bc5fcc7aa61063ed3d1b92e63166759517f3154529e8785bc7583f45fd692828592f23618217c4f85725e75a7e3ecb70558c553c46c898fb27e9799e10613c668538cd46cb589f8d11d69782d2514b31c64b8fb304ff06ccfd0d52366296618a3544f9822943ec3baca8c55143ac9797f4fc5ac8da9e5ba1ecb8d98608fd3ac14e5d96f27e0ae1fc3582dccd29d1b0a5b1676cb192e3ec1cc9f1d644d2f1af14246c62c4f8eb2266bc868fb4bd4f11b17644c5bceb2960d992f3ac8596e9f84352f53c7197e15214e1c2a098a1c2314bf19a2162fc708a94bc5cc29e758cd46d61145146b585fa7221627c42c97304ff0d99892725c4c083ec9e90eb0a7e5bcb192f06289a5b4c897f1f61d61025744d2da314b72e2a286bc62d3904d18aa296e10e4faa627e46c6096153c27a4fcbf0b6826b2a315452c25b8ce87b0e14f46c31410e7e8d52d65d8d306290e5185143f8c562c899661c660c316c394f46c3d85d9731a6b585289512e1ec408b3394bf00dc5294f25c4387b0ce28ab59fa1766a8c127d0f14e0fd14651428d4142c8d96e04b8bf3f50f0c5a1e44d6f2363946cd3f4bc5bc1c687a724bccf0b319a1668d85cca198a33c599462361fc508b3304ff59c2c64e54128652c0a72ec61ca59ca978d32363046aad20c50a114e5d829d6f34d412862de29cb49712864bd4f0bb23635462a960a546c5d861c9934cbf0418b352ca18bb29e21c973f42cc2963151b2a4282b780d29661c5bc385875b4bb0a70be286709a61672d271982a28608d318b1fe17e25c598859c63fd6718b1feb585f897182b1a8a145189575672de3fd3d0c79672fc5d8b352c314608628c152d4f43d17)
)
(br 98
(k 8 15 0x8982a62ea1e3251b16e42c0b2879aa28a50c3944fa162d645c54ca0ace2dc6695911b2b2a599e10e5645b9171364fc27c6d03a6a82846d046c4daa633c872a4c937c52cb3959054a1619227c29ca928c27cb337c19216a28ce11668d8c12fcff09f9aa52c54c608710f20a321cc937c2ba25c9f3fc7085184a8b329e8d94114128a6f85754543cb70435530da27c599be1fe59c9c8c92a4cf3ec45c1743795937c1751b01e487246b39132b26a8ab34c0df3fc919920a19fe1bca790f2c26483fd431be4e559059873324608992fcb7027ea195321e2fc9510f22cb7384eb)
(br 197
(br 123
(k 8 19 0x1672c65acb98302344ae9a543c5b4709d69c8df564605610eb21e58cbda5e4c46642cc1c535e6a4d11c533a408956943456f5ccb1a5e18f2ce58d9919d5645cccd9836a5390cdb5234ac8887ab2bf85cc45c5dcbf35e59d872c6cc86955d1772e6ccab236a09535ed296f43c575736a56b514272d585acdf0b34e587187604604c493932eb184e58732e6255d54c2d666cc39915144c4c896331297a9e2c619934ac1ade5ec8b9392ee2ee0b7324378d51a6b7a46a182cd430cf1c2c495d09794332458d8f1fe48c3b0649171aaa18e12baac82cc33daf0cf6152f5cd4b)
(br 139
(k 8 18 0x398a92dc5589934c27a5b92f43c58469a1605653928250cb71aa69869a2617635469a16708a28385412866682844f8992dd3d09f1325f9fa2ce43c2e29791312f3722262fcc1b32b5897af619514a4f5992e2644c7acea29611970cf2d2b7816e42d9321eb597f514bd96756427a44c87959336a2991089a62b4aa616e63cae866adea0816627a60d970598be1e57f2dc5acd55a5431130892944095952cdf14302dc6aafe3354337c60c9ea3617e46c858e11aa3050f02bae595359cb196e7158715929e50d2338c2fc2daa09592cca18ab18218321e5bca096652c559be16e0c150cdf38cff)
(k 9 19 0x505690eda86574eb27228c78d1b0a18fd28a6f8a31430e11bca99d646cb1a5e16d33a42cd28b9a5eac87d8694f09cb1025cd2f272b797f5141916bd45312b18649631d62d26bd8f0e11f642c75afea9a1e1832b26f94b1632262d637cb189756458d3d1ad2b2a794b43c5bc2d216f3ed452dd0f2963260972a6c99f65ec3ed6f22646c5150f0c952cdf03ec879925b9d697825d4127238c12e87963286ac858d4f60c15637d6f4f419d16f3264f5895a4df16f3ac8791b2f64e52f05cc919d62b2ec86f9a233c6696e38c573fd971452a65849c891ade236978df2861415bc3ac8da867f8a19592461313127f8cf2363f54f0b1a7a306a79590cf52d0f0b790f2962ac859be21e42ccf4bd9729c58c10b2c29e93922687aa65bc9196b0254a98519927d8bf04a8a92e2a29392c2878a796342cb70a996e708b19d697816b574df1d6a08b08b1a5ea794b3fc0a996e7d87591332455a5e25e85838d4f2c64e4a59fe4bb0e046cb72f6176b794b04197625ccf3ec5f9130d78fb30e5b94b3ad2f1431612864e4a58c12e6574eb0e35ec518a794b2f650c75a367f8b596f35a19e674c78bf1395bc5656b5140cf4e47eade9e94f0bf16625d4b43d7705ad4532221606d5995acce97142d4561c3f5ab30210b3f56f0a295d5057b236192a59be0d55ac324b08c11aa85871a4628a312a593d0d517e2ed3933d0f1410df14e17629c5a8c11aa8585ccfb2de5b8bf0548e59bece99ea28644fb29e8d81fa5d88799e7d91b2269ca5e1892c29e93111b25ea78b7a821be46d4b3fd67)
)
)
(br 76
(br 241
(k 8 16 0x37cbb8e317e09f0ae3dcdf1669782cc539523dc2fc5393623443cb796723637cd333c3dc6787d14e26cab1732a653c3184a8571022acf72360b32a6758a343c1662a50f0813027b9f61d615c5585f85f204df1c610d189204f715337ca091b0810ae434549f638ccf2dc2dc22c4d9d627e7194f0e343c0a33dd3933d230e31390b737c979732ee2944499e1c660817e358a71c6438ab34d1709191738c13e59917156294649be1365f8cf159136699aa07d9465bc9f8a79c72c65bca9a1e5cc918e314f34cb70cf17e4b85b92f1aa33c5f94e06090e53d0f24608737c678d35046cd73226b386f829c5f96e698e345d0b)
(k 9 19 0xe32dc11628c56425459a5e7590b2dc55861cb710e71828cb715620c1e4978eb1563e85b89f26cdf15d0e5973664aead60a5b5e59c419fa5b5850970a31c62cc4a96e2ac813dcc916a0a31c66f8eb0ca96e38cb31313dc8697e0e628a4f50f29e584559a614a1c65cca792321e1c65f96e0df21e0e36c45099714e2fc8709653cb734d170c91c629c528a30899be26cb316a1ee38c8597e09b3dc6f8b321e21c5a8bf34cd506fa2e3dc2727b84f26c6989c9b10831fc5188dae21462cca9a5e1171a640a8a5b85389b0df22e5995616e38c44cb388337c4b8599ee648a58989ee21cbf05f95216e2f87b90e5a99e12338c29c418a110e69834c3eca91ca9c94f0a59f645c72a3614a1f6504b7161332694a5ab29784d8d995321e5b9be678254b712f2c22d4cf05bd312ce6f8cf2fc27a624fd33a584d342c514ac93d14550458c7b90f2960fb6b498b622165dcd499929656cb89596752f04f5451a91426755d29654cdf13d654559fa0df1565b88792f5ec7ea361412ce66ca59be1027ba866483248bb5a48c6655914b123504a18c14343dc44c7b8bf34c95355f909190f1be564254aea1613d43c37c8796f09610ea796331e8b8eb34cb7038c871365b8eb2fc21a45c4093634c3e8b793f05994620cd999d0fe7288b0e31665042f92320446c592dc28c9e87188b8b7204b313654845c9b0df0df1ee3e96e558a589c8971a67b97e1ee17cb533c14e6f85ecf71be43cd303989b2b26f8878df1366996613634ccf07e8871a63789b0725f86b46d2e25a9aa14638c34a7591b1592a6878b1a9e081514df2ba1be5056f07d12a77d3f2dc1be38d8719e4b8d78c11be674b082cceb14637c2ccab17e7e82f9135ec6156d0811995ad433dc2dc44cb30872fd6732625)
)
(br 241
(br 43
(k 7 18 0xa79673dca323610f5dca78ff19e46cfb2dc29e33cb714e7184d8cd34c3fca913f1a51aa9887b8d31aa359672fc2948b8878f722e708cf16f26c4bd132ec25e2ed0f0cf1aa2fc5da7e34cbda1608d9fe5f8fb0f72ec46ce305849f96e294d113e6799216f0bf53c6696e2263fcf722e6f8978df24675870838c538fb2ce42ccf1a63acb51be0f72acc90a31ee236355310fd1aa37d0d08725e0dd672fc6d)
(br 32
(k 7 16 0x408608cd2ac1361f4259230a25990b1122364bc519671126699e0438ab37c7198233c5f9aa0a31ee5f9c20719823fc6696e0d11c62a4b723405f1f643c7196e2cc5f92a2345385b93e17e27c9b35417e3d89f11a7083848d33c83)
(k 9 19 0xdf07f85f0926887114230426c26d0b1c63fc38c4b19a2e96e03b1c62a4b72341c65b8eb1a61a638ccd08d2ec4bc3597e7085b89f0b716a3445d048cb32844f89b176176668e1234cf07f842c519fe6f846d973ec58cc986fade46d4f05f19e9f83f87638cb70678fb2dd770e30df2362367d85d87638cb759c0fb2dc5da5e3046f84bd8513e6e4fd0b713e05b92a25c4f876195b950cf732410b1466896e3241ee519132165f85f9d62ce5dc758f72ec19e6f8fd2367194a0f717645c2b27bade0ec8d85b8cf22e7183dc8b8be69aee06bcbb17e4a8633dc85887885a7e7d82545f34d6309516628d1305b91a1731f60fcd112a27d2f07b96e5ac91a2e4d9aa0a129e304df1a62d45f850cab08d10226cb31522d47d8668f738c7585590b2fc689fe11a17e2d4598fb46c1465089f966174df06ccb317e4086f8f72ad2f33c42c7e87111a0d119e7b833cf71be5ad1726c2ac598e319e3e8174c116a164ac90e6a87b828ccf13e5a91715221a3dcbf3842ee5596719e27c5186796717e4b813e598bf14621cfd1c250cf73246d0eb17e05a8a92052f33c2fc599592466a84f8bf15217e33cac8ff45ce109f19e0719fe27cb319e4b88732419e8796f11b3fc6a8e302c65bb8e50c7fade1fe5f84fcb70f63fc67b5e1c76bd2f14325ea79ee2de1fe33c979ee4b8b790b0ff1c253cf729c4349e89ea7e21e3ec504a596f3845156d2f6978878fb07617e33cff5ac294e58d797b5744b9734e438c69a361662ec69a86bb83ec4d89f2627b8d31c612f2867b8eb1c66488792f42c2161e4b71d629c5189799a38cff0354529662d5391312de1952f33d9713d2a62cc26cd321614a6789c9c61c646cff45c11725e2cd772266a85f8fb1c67f82345f0b7294cf05b8bf19e2ecaea7e34cb797b42d6720c2b)
)
)
(k 8 16 0x4f871a161ca44c518df1c6434cf01d3543ecce9670f722ea19532f62a6b08a1a9e29e42c608a937cb710b136354708c3ac253c1441e50d30e0a26694ae285f94f0434459ee3ec6f96e1ecd519d0df4bcb094342c2ec8688b1662a659cb729e67b6616e6ec7b8868bd9f642c7b8eb4bc52cdf16f21ab08b394f50d5907b8e32dcdd94321653c16e9c94f33d230b31c219c5a8e31611be678a9098a7a1e4448e12fcff09f16e574296ce95216613e25c6d17729e1fe44d2f12f3548d92a16e6c4a96e41fab3837cb73ec7b825d2f1feceb0a09513e5b93633cc9)
)
)
)
)
)
(br 123
(br 102
(k 7 14 0x46846a7a43453c38c778e15dc2da34c869421a65989b33c52d2326287852c9e90d182d797526248dc317f2ea52c6496b1311611e64194b434435590d350c37c7785dc67bb6a590f2e65653d079a964f5255ec17b52c698cf3cc2e6679c2354b50ef1c62dc38ca516602842c8812e25748f1e66d86d95d3554b06cc795632cc509b6355410812fe5bd4348cfd)
(k 9 25 0x8d344588b91c21f408b26c264a74d4b882ec33cfb192a2864a9621e6093f3443689c96316f54c25ec885934a2e28786b5315cc2e6469911926883c9b6505455b42342964fcc92822725ac8d0cf262698e1312878ed92319217f2ee5ada9504acaf611a504648304b9b525dcac89527eb58a0a72a2aba6a85dcfb27e4c4a089fa4a3221435bd234d45d4a58bf06092f176648b70b728252c9a99e7582ceb79413ccd30ff24a3ece34f4b500c299d2644b90215c3e88f2dc27a5049f96e1b49f10605f2645c88f0ae20cbb187083316a595d15d16e5bc5509916e9f85bae659823c3996622cbf3ac2a62dcb98831a62fceb3bcc9025c79a961463ed3f324df22e38c13e5f840871aa616e979d605fb6a5749f0c92057727e708c28d302cb0a6242ad2312e4f826cb9a965ecae84d97b2969191617e2dc26c8b4fcd505905cca134ca59d638c9f86547088714a2f8529560be4bc5282a8a327e286504bf9d64f8ab0caa464bc50c4bd4b18f5cceb1564b96617625c2acb31f425c518bb09714325e4f8732cc830bb0de28c3683792e4fc5588714a2c65145744ba7e5991e0ca966518d33ec2ec284a08d32e6758ab27e7799207d11e52cbb14b30a5393f1926a9b67e834cbf05fcb68d31fa5ad632ba36d4110f4d4ac83ec7eade34d4309517226a5f8dc9b12f64d4a0b0aa583eca58cf2e40be4c89b2fc5d8f195920c5ba7e6a89e9432c6143354c38db3ec4d49893d27e8782cc5f9e645c26ca19aa3ac1d63ed4336d4b304286a59991355d49f83545b97543c69b4a1d633c9f8878d312e608ca0fe28c758929a52d64bd0f29634c8d3450d)
)
(br 83
(br 90
(k 6 11 0x4fd251aa3349a8699fa0974946a97b2365142be8b87f26a1fe45cd14f42967f91711746c9899a3f4e307fa6a4fc928678c14f4234a29c23f4eb)
(br 112
(k 8 18 0xa09351692826a8a124a0bb1e4af8db0db14645c8798a2543fc0fb50ca98d32dcbb9d62ee678399c72c628d3f1ac2c6a09350d3156a1869af62869fb6a0df25e34d4305b98757d3f6241b6bf9255750d0c50674b19d65dc9f8d61d643d894356d075a1a2ec3acd30928cf3fc8987d8ab22eac98a17612cd50bb1565291a1433ac8b87587586d9c628d870e35dc8b97e0b116e4fcfb22e42c719aa0b117e6d9771d6699fa0b110d1be3d8d52ba22e2dcfd5a42842fcd10e31b62c85a4bb1c6bb94a09c9564bc21ea5b3a7282ca4a12f5050d33ccd)
(br 139
(k 7 16 0x236574868cd2246288789c9562169799e0a9a3650d5f1e3156a78978ab33c3d8a52dc25e679831565f8bb067a3617e9c9433fc15f2164ba822fc33ca79630fe699b605294b29edc8d317133a2c42945894f6e458cd548c53c28466b72b4828cb48a152c9a93927ac286681d4d317c6736c879fa14f10e588bb16e098b2eae88d31433cd118216e2fc698db334334629fa77863cd31532c24e50f07f17e43c8d97b57c0d519cd30fe25c3550f48ce3)
(br 106
(k 8 15 0x16e2352f04d4b3156678bf43c29687a2621e2ad0b067a82698a98a303710e878b488b42c625131a22ba43459d450fb50c3ec698cf146a093f2dc1ca5c452c1eb0a42cfd1a21f613c2648790e2fc89a1a334a505a4ae9f634c52d0f65c2356756459cbd854d6752ca1865d0f5bcafa6a6f829628cfb0b79f65bb1658ca190b2260a330a34ca591350432ace1632a652d6957c9183ec5f90e58d3f36c14b236c888d27eb39770af98743c9f97710c156878df2ece3)
(k 9 22 0x43cb30762a42ccb70b327cdf1762ac46cbf0a08bf2dc2c4df24a7582e88d3bcc5052c3985d86538c5d162868a590f314779820b30ab504a585b9466f8bf15f2da53c9c94338c2dcef33424a7589b0588c110c3f9c618a26c9f1762dc5f9a215f2fe728df1de3fc43c5995f4bc1854f0d11d63bd6f0d114b2be13f5655d1413fc2be54d5d3ecb6857cdf4d42baa59de628344df1c6304baa1a0df43ca78a78e33fc34cef3340ab52c3fd1b43c564d30df50446c5046995654cb715f4e4e504da1e282898fb1de978868a599a3bc43466891132344e518416620d9b075906e595310f2ac2cd410ac98a16e669a60833043ad533ec3fc5b9353bd6f65c3146885322634c574b68a58d3334ef0899564bce508da9634c7d9c6bb815f3366990e17cac8b314a6f82965150f1a657ca09be4e51308795f2966f8bf3fc4f457ca998a294fb0574a2a1e52c7d9be2dc9c8c788d296669c6b399e05b8bb3445c8588b933d0d052d2538e6798a34c494a199a18a7d8fd48c3142ace50505691824c4df2462fccd0a32822a45846f9532ce504e51f66789785296929e6f8bb17e48cd1037267ace5a4a795f37cd30c527a16e668cf3bc27ebb846ace19a2947f38d0b0a285905d2721ed5a525574284dc96924a368a285a0791452845d4d40a984436811284208491230f63c815c3309653cc283ad695c4504508da2a4b13f40df3ac4b92319e5087584f1e458a1a1231d66154107b16eb48491231e43910d12a0a93f486bb21be1a8296575414349ab0a4c87e848db930a5087f34a0f2ae83ec699be3fcb7ad20599f634cdf434753145a42ec6787e956a08791062dcb381f4438430fe6f8a19392e497830eb49be5b9f614f27e8d8eb0ff38c8997e08dabe6f9a67282e87b14a0fd1de52d6910d294a10a5ad23f4ab0a19621d4599a62822cea58174a5b2eb48a533c9199a2262941de2cc75ad269923344db)
)
)
)
)
(br 139
(br 90
(k 5 8 0xa29c23342fc304d32829e81666a8d319a314f33f413957d3d26a48ce3)
(br 126
(k 8 15 0x2ec9715614a4382d2668224cd12c5d92e598b497e1872c65cca515625c488a93942c68794b1a625c17462cb712e21c52cb8a9e50d2330a629b60a08bb294508911525f85f8cd1b66989b3842dc4b8bf0a596617752ca097e6a820cb59351b65f8b7384699e60a3156294ad99a2dc698a58d30b598571c528e62d242c69b165f8504a597e34c14a558b73349b14319a1452dedc8812d61533345b8a55a4c2b161222844c8a926cb305530a21c4d8b5ab6629be0698db2c45f85896e668a915b314ef)
(k 9 20 0x3443683846d1a643cf48a59a26282b28da9619e5c5410db0b395f16ea095314552cdf145272718e13555d06f8db1de2e8e114b354fa86f8f30878d32be6f8ef3148d4d42f6354af90f4e4a78d69710e31b62e26f9aa1aa3bc709ad505455b41b62ac6aa962d22dc5f9a60db0ff304688d552c34462a8617e2646d8b315d262628a11312a4b6a826f85d8d314b29e1aa5d8508bf2dd6902852f33aa095326a678504df1fe3cd5b38453c9a837cd350ce343414117e52cdf1e60a12865d8e3296354106518df2fce10bf16e234a905d8a13847196226a52c7989a9be50c918a934417e6f8b49c62c4c14343454537a5285b94b1b65ac53c699430af96f2baa08afa861662ad4b37c2966f9fe14234c52ca19be6d850ca08bf29e6996f05198a17e36ce12a6a59e617e43ce34347799a17634c58863cdf33c5745fad6055284558e31322c4db14b2e6798d28cf5dc166574b5887ab22dc869be16d21a589b62044a811aae8d32c46088112a7784e4a9a1e1b62ad5f38c3bcbf33437ca905093117e6f8e305ecaf90b284449be169284719b61c636cf3334a50235db37c71a6a0bf16f564df1e632215937d6904b9be204bf33415f434df1de4681d4cd0b71b660836cdf2ccd33453d09c92f3444484497e2ac082588e110f1e428941314156505dd2540ff3443c9870c515648c8d52c16e69a624d4077af6a58d32b246a72ce89c9411aa224708fa1aa4bc25eb189b326585412ea56434c34d6350c0db4bc6992358c87a9e07097e314df0c52d26da9686815f2b66f91b5a437c8da965f826a6f8db1462a4bf0891626692f0bf34454cbd95f2625ba1e03bc98ad26f91b2725885f96e2646d8588a933cd30cf1a619e2c25fb1617ebba829e8cc88d96b1aa2f69c91a17b272bc9811e46149ca822be33a4c4bca361bec48cd2d628252c9196b35569574e5)
)
)
(br 179
(br 111
(k 9 17 0x1f62f8418f33fca7857cd323ccf04c87e94a1bcfb1425d86083347fa8232e5088d314688688c53ec9f15d0fd0f236c33d4143c7982ba4f47ea826458b3ec204528fd284b30a094b262c5879a9e5f822c33c33d3f11356ca30d127c5da960c91623e8868d12ec0c6c894627c2ec7191e162304a103599e30433c793150f11b07e9422ec54c3c98a3450f34c1b13154527a3f4514ae84c46791e629a619e14436a1e21a1926cd5d285410b91a227c50842ca30a32ed3f0a994b1c6878628a5514cf3ec14a4fcdb1c64bc5ac6d82e4a91a236c62a9642e7d8a58fb31ea79e65f90e0609421f40c65195f2e471ca19830d662818c859e64bcaf97e1921e6a595f18a2fc284db6cc870c90518b336d4b2162c2a08978a99b631427d0b64c57ca9a6233d8b0688a28c93049f8a2a362fcdb1c61462e4528e5182334aea1633d4f0a990b2be504d890d314668e544c9701aaa2b226145094a5743149a93d2cc5149e8c9304678262d8a1a3f43f4b59614fcba862a8a0cd18a3950b1e61925d4ff5754109f93d5ecd88fd57cb7)
(k 8 17 0x21e514c51822dc4b86284fc57216878b728c33c599a605194b3fd3d0ff28646ccd14343442c2c42b8bb17725c11a57cbb16234c8717e42d0f05f8b343c5a99e2465b9aa7180972cc69a4642c5f9aa30a0bf15325d85324668c50c9b161ccb303353954caf95d1930c22ec51a969182a45f90e10ed9a7e15225c0ae518973142466297634c718bf19aa79b61b62d45f91b1925b86cc398bf32466a5e7e81f66aa7e4f44e49799a19a52c52c9ea36878878c521638c699fa0bb16638c6691b3fc6a92f2961fe354cf0b343c6991a27e17e7f8cf21634c2cc678bd97e1b662a1ea08a59750d543c8d8a59753344fc52cc0a1e34cfd644e50d985aca08e6244c52b238c5ac1cca5b6653cdb1411525ec8585a8d53146d99e16a18a3245aa4636c5f8e32825ba7e0cf1662dc8b13f1c63345b9462968d9fe0cf17e5043f4db4fc36d1b4bc24a6256f34cf3)
)
(br 187
(br 67
(k 8 16 0x3ed930fe25c518bb2965bc34c33d5f15b31452c918354cf2164c8868d33c6ba8bfabe46ce30ab1c61462dccf175584e505b98a4f4868e53ad0f0bf14617628ccf0479972dc6889f17e12518c8697333ceb0369d60b52d6564c51325f86a8d104e0e45296b2464f85f8d125c518ab06898a5b9e69f87291b0b70732fc679f60cf2d4a28e113d3942fcfd3ac16f1ac970e646c3f4eb15919e4f8a315679a5e0ae8fb33c708eb156a59752da1462d243d3d3342dc34ccf216728698a31563945b8e33f4ef)
(br 51
(k 8 16 0xa28fb1135043349a9b152c0eb1ca9e8e133c5592310b19e3ac729321aa3447093e2b25acc501d6628993ccbf21638c9196e9f827c5590b16e48d3f57c2fc17e709f61ca8d872a260e524a58c5b99e3f4eb13f1d646c7d89714b2363ad5931e79a5e0531a61ec418d133c6284bc6a9352cc53cd3216728fd0831a63141c2814b70d342ce51827d89a8970a59aa4e49291b33c2fc4188f3841ca558a942c16634cd50fe919c60b10e518a5f99e27c598698c51665b9233ad0f07d9232ec18a5d9c227c5585d90f29642c8d8e51f6678b18830cd272a58b99ca5f86283f9c227c2866296e1b3494608b72365cc2999e7581fcb712e27c5f8ab3cc2c250c7985898217e52ce143458ca794b09750ccd139286334e538cff)
(br 43
(k 8 17 0x4bc4e46899e3ec43c7d97e0a326a50cff10f42c5586697e1a2334868e5236679c60c928646cff0fd1ca9789f04787b4948d92f33ceb0eb10b3945bc8790b25e46ccd1fa7782ac344bb08e2fc4d42199e719aa19e1fa778779fe48cf30628a128c4186a94329e31421e3d8529462ece119e7d81a24188f1ca5d8bf24646c8583e8e114a2e4286729a2324678b53ecff1312466985c8ae8e1192628315632e65f86293d33c699d618a10d4fcd11fa3341f4868cd106708d33cc29e50cbd8a28832be575633fc2fc9189918757d3f38c28643c719ca3f43cccd3bcb7)
(br 35
(k 8 17 0x6783d97e3ec8582be4687f1394d4cf15642c1934f478d3f49433472a720cd182394ab50c3d9fe0c61ec5190b2fce3033c858a343c598bf0be719aa1fe27c57cbf0e54bc29653d252364bccf3ac3f48588599e0eb50cff3cc1b125eb486794643ccd1f63f419a41975146629de11b0b343ccf2162ec9188791b17e2ecfb14527e0be4bc3990b1f6b9866a861f62fc508cf28cef0358cd18a5d8a32361fa5848d8bb18a33cfb15d19a779c205f8e62cc9187798a5d45a9920e650ce118233ceb0cd1f60c916a2fcc893d4fcd11c218a759e60729f62cd0f2de2ec9f90b3541873ac2725893d1925d9fe13227a60cd599717e61d5f4fc779c60679ca3850f34cb7)
(br 27
(k 8 14 0x16a434668668c142c344d8833c8594643ccd3bc7e83047e9c67d82945f8ef3346889909797e2eccf3943f4528bf1c63943fcc5072a364949799e7581fa334858cf43c5f98738cd50990eb50c5f8fd2160a3334ef3cc14121e5d8a33347e8878b18bb21e27a234ae9a27d85197e72817e7294643c43cb31f667818a4f53f344f30778c512a2d4c918233ceb1591590cf0f626aba176868cd02fceb1563fc7357c46c518f320ce110b1453ecd5081cc39d65ec57caeac67f8ef0990bf57d3f38cb7)
(br 19
(k 7 17 0x334559de1fe3bc324bf18a48c799d60c519a3bc528bf1567f9ca354146668ab1fa1de16143c4b97e27e8592339416143cb18a098a728c11927d85d814620cbf1425287dabe3150f2363bc3bd3f3840bf3153f236384f309111a1de2cc2ccc512a2d4c917e1667981ac5f98a708c13ac384859a60d33948593f354b7)
(k 9 22 0x1020ff27246c60a7a2fcb50a196d3fc43d0b17e2da6799a12557c9a94343415d52cba99e2ec6480c9494bb5a452c9e90b28c8799a778fd12f14650c558c523623638c9c99e48c38c67a167282866490d14a7f8bf12531450c2cc5f9924f80d64696a3bc628478e32727290d33c27d233ac1a24e4b185f2162fc42c3199e719aa1323243f8830c933c859752860eb50cff05f99a779e628a10265c6289925e7e93516a28653cdc9a52821f4469ca42c6084082c24bd0f2ccaf825e9e95d43c7597e7299e16621e6791b24642c5d99a1433ec5f83fd0f33cd110f34c574698cf27250c9f9aa04195f19a314ff2ec5f8c58509fe5191b16f10d2945d8cf3ec4943065f8c50fa23c73286758868fd19a699c23222c24e4c99432f62ea57caeac67f8264c898348c5f89e98313d306c38bf57d3f38c0a098a758a33fc294869412462647e838475b0633cac98a9f8d33cc33ca18e31c21c25d4c52da1460952ecc917e2828799a1e638cfd3bcb712f28646c2c652cff15f46c8585a94521a3953f08695f2da42d2527246d0f07fabe2729a90b2fce31fa0c118a7f86899e7d87f8cf1622ac2ac7e9c60e52ad4306699e1623ecff28cef0ef17e0c51c6648bf14a7f83152525e3bc4e4979ca434cf2467589a95f2163ec5f92f0ab02338c6291b2161a27d84b33cd5027e43c5f98a4bcb3135254c90869430fa234ff08791b2cc5d8a32163accf39408d43c4b88321628ccf17666821e979f62fc6795f344394879a60cf43cc39392864fcd507b0d314620cbf0a32be34cd105193f17612a75aba176868cd314e11911432f62ea57caeac67f83c64199148c5f85a92330e2fd5f4fce30bf2863142fccd1c63f4ef2dc17)
)
)
)
)
)
)
(br 203
(br 67
(k 9 17 0x1e6384c514a334868e51132362d24c4a291b3ec3f43f54550428c66c6699e2366d8ab52c27a6c47e9f610b26d131d62a625c625131c62ad4b0648c524aae96d19a3ad1b57c26ad68b13225646491b22652c1927589ea26afade6f8928f307f34cb782a62f87d36c6285d4e3136af86d8c52beb79be5b826c8598a14660ca0bc60e526c2d4649231251caa598a78ccf0fb23648c39abe08d94222c52c9b33ceb0a318205091e628e533c4b84b8be6d8af89b2ac2161fcdb033cb13ac7990b23c37c6795f26cb74fc0af95626cdf1a636cc916e16b5149a8fd1d62be3121d6929455742b6799531d67ea965d4c50af9b34f4a78a30db16e7e99a19a33c699ca7786286d88f1de6689c8df3940b73ac9f98a38c4346299e1693146789736cfb0db19a26cab1432be234159514ba931282ae96d3141be3bd3d236669920cf3ac718e519a28d2303446299e758e119a2acb53fc27e5acb799e07d3ec4d8ab0b7972a09be3ac1431de649414f4a28e51aa1f686aea0549fa6f8ef1ca3549907d8cf04f460b663356926cdf1ca1be758b99de1d646c3996e1de42cab57d2f)
(br 51
(k 8 21 0x25e57cdf02f8eb2c65cd0f2be4fc719b616a2ac37ce342c5049f9e604591e20ceb21610c558d50eb1a2294668c136c2c49c8d13947983ac5d0c536cfb0a5a9e4fce333c10f2266d90b2a66f86d89f24654cfb07d84b37ccf1e6b78588f31c61626d9de0df076529231d626c778378a11322accf0eb04b8fd083385631d62cc4da1e17c43cef09b1de33c58d0b4fc3bc2f8679d697bce0e12166f8ef1e60514869414bc85b2634caf94337c7e8a18d3384504ef246c5848c87991334aca9e04f4831666da1e4fd635bc7189782f1e636c37c979631b6418758db1e63445f0eb1e6598e31fcb7)
(br 43
(k 9 17 0xfb15b1226f86296d19221e3fc518519531166f8f30b9ad23ccef1c66687283f56911a628154c5324eb00ca6d8cf23c7788331471922588688719920e26a8fd19a1fa418a12942944d87798a12a26ccd2ac18a35438c6a8f31de6699e0ef37cab07f8c91e6344df2c6519720629d619a7199e2acb50a11ca0a13f52319e08327e6d9c23fc1a22dea0a1646c146a294f2f629eb7a1e57cdf050a1e698628fd2de23c5049892353cf30c909fa463fc8795f314798d33ac28c688d51e636c27a4345a9a2354a50799be58c6999e21e37c648cf1a63cd3124612a33c21e4a98a34ceb3ec1fe3eccf0cf39406326a9e8c51fa648e515333c919d61233ac4fcd119e334f326c06692eb98cf20c398eb06d92e33c314eb54c54ca78fb1b6799de29e48caf8af8fe7196e11b314688c908f1e614a7d8689061065c9be0c536ceb0db38c5a8ab1231412be1a2879be3fc1b69f93112e798919a625e54c798d33ac1467f8f31aa36c2d2146868b53446a94a1aa989230c51a6759f61d62ea798d519a4d8a795f2724fce32dd87)
(br 35
(k 9 18 0x52c8da4a19a216a08588c1156a585888598223655abe21628cfb37c03f36c55a9e26caf83ec7298a294f195f0e526ccf13e9f820c558b12261b6599be0be44ca59e619e728eb4bc48c2468698232437c7598a1a21b646cc525e72850468ad258cb792323666819233cafa7a494629d619a7196a7f83246782f88f1f622cb110630456c6d9666f82c4599b642c4d8fb3f42965ccb78cf62cd50cd1a218a678a51361b64bcb33942946688d0df19a2347e9621fc33ca3166718629d68782cc0ff2ccfb1a61434bc2f5ac2ccab2a66f83fd232a619254d2f3ac798ce84783892e588608c916a3cc72a7a16666827ab58ab2a648c669362789f94521e6d859826d7346c9f883083136878eb4bc0a29363956b1b658d0f27e53c918f328ccf0c905a9921fe629d62b26a85188338453cf360c43c4bccf08308319e7d8c51422ac394678c550428a53ca343c3345588318a399be1ca33cd303050f1be4fcc513d19a48c699a2284db13f3cd0b057cdf53ce7848cb13fc2be588db1469f9c65b84f82b6599be3cc334e31412e66d9fe1b614a13d30654ca7ad23acdb1566f89f57c060a166d95f37c718f34fc1132847d8831362ac3fcb337c75a5e0ff2be53cdf15f3ac7982bab595f2a66f8eb2463cd6f27e1930c528ca99be2463ecdb1a63cd0b15f27e36ce32dd87)
(br 27
(k 9 21 0x2943ec3183b03247daa6678b6a16216518ff1065c86898214b54c519566f8334334a333c324df3bc25e4fc9b13e28c559e62c606520d4f19e23c3ec6482e8c90ea50982294314ab36c0c521a678f32463fcb93ac0c6758a31aa2acb5037cc988648d0f08d1027f9662be10b1fa558a116687853c86a6a21e4fca7a16678608c93bc166324db146334ff38c1b64184b9f61b61be4fcd50f31be668c210f1666f86f9fe384324eb0ff3cc16654cdf1c23ac9187d9e6b7850cff0f32b2b798a1785045584bca33ec879be0971823450f0f390625c519233ecdb1932e654cef13f3cd0b14516a37c37c4fcf31de2cc72a7a1de2cc879b62362d42cd0f33409b3ec558db5cc4ba5e1362842f8b30c53245586896a48ca333c35654cfb2463bc48d3f0db27eaf9c65b810cdb2163cc3ec758d11ca38c38d391e67f86da5e21e4fc7f8919d63cc25e758f30f33bc2f04fc919062462f9b63fc4fc519de3cd0b13f4463bce32dd87)
(br 19
(k 8 14 0x16a43446cc53ac608a319a296334ef1aa18a3344c8a321e354979ca6783bcff1aa0ec1fa668b492250c1d6244c519a7796218a8983fca33ec1e6778831aa6081d94a1fa559b60c53fc3ac7d8ff1431fa979b61d6799660831f63f89292e0ab1f648ce5052a367081663f9833146083c82f0be679d67f836d1b0b51c236c679d697852848cc53f4678344989f633c629ca1a21b63eccf1a60ece10c53ac4bc9a95d27a25e7d83f46aa82564e51453acb343c57c6d9631fe42c518728cf1fe27a3f4f320c2b24bcaf93d33c9b4fc2165d4c5051a1e668fd3bcb7)
(br 195
(k 8 21 0x6ccc1aba51450491ab61b61b63fc558e337c4fabe0b11823447d89f36c5590b191306494ff53c27cd986f060cc52166d9fe1beafa7e0418b336c2f89b192146859131fe6f86d8b3394798728b53ad2f05c84d956648f315f19227c558ff1d6628e30f30a08a35a4db1c6668e53bc1be398d31063cc494fb12f27e598708fb1e647813d5756b15668c6995f2a66f8699d63bc9184c9753cc2f13d12f3f4ba8db12a1fa494cd0a29be4fcd51845743bccd1d66286681a62ccdf3ec294b18eb16653d0f2826d84bceb38436c75a461636ccb98e11d648c559fe2be3fc688e14fc13f36c66a9e3fcba9e63f84f4ae95f2a653cdf1c20979fa5d4c918a758f360c0ec6689f12a10f4f4354a7a5ec58648d32642847e85c8a53ec779b6141575750df1e63bcd596f09298320c779b65d4c542c4fca289f9b660c3f97538cb7)
(br 11
(k 9 18 0xb19fe3548594f27e1fa23c3186f236314858c5b1e16617c89a5e19a394ff36c18a8782c497a1e294db1c6758294db1660b356ca790b43c07f2ccdb52c43cab37c2de346c78518de6d95f21614338c8d9fe1b6354fb07f966344719233ac304282334b32c464852c7d941132204b336caf8d50db42c2cc4d9566f84d8689c620c38cfb0df3544945a9d636c21a5885598a7299ee3842cfa972304588db15614311b57ca59be0c1174fb07e9922d4eb4bc1466f8e31b64bc2fa7e0fb2366d96f02c4db50c5585bca2a82598a337c3eca19233ac36c9f8c88db57ce33fe0712f0b916229654ca310b21e559be0ab42cfd024a2e9722c4519be7d8a186f9131a217c7d96212a518879566d887860cd991337c978fb36c918c92cc1253142d4a51254347299e2cc192628b336ceb79c33419a648fb2160be53cdb54c324e314b21e26d038ff28cef05154337c6985287536c0c9166629d6344698df1061a620ce1031e5983d43c918b19f6b49b63f9831de0b4aea7f9231de57c9f8db0db1fce30d31b625c5187f92a0e51be8782ac879be7f8879d65986481fd0f25e6d8e119e48c7f9060418c537c708a33fc1fc67a9e3acfb0688811666f8d51ca48c314394cf3ac3acfb26c43c2864c48137c20cdb42c24a3f4a1a9e29e57c3f97b3fce371c5d42d642c559be3ad6f0514a189b3ec5585bc488b32f6a1a826f8eb4bc4bc54c39ade146a09de2c60c25748d85f0fe2acdf2de34c2de67a82a787f8a31a6918918a09322461fc5a8ff3066286cc9736d3f81c33c3ec9b0fe1cc26ceb06fabe60c858305690731666f89b1c23ad450d29c29c819e4187311e6286f966a0a1e02a61784f3ecdf0df43c859361b63848589b1cc3846d8cf3ad2f048ccf3ac858db0cf37d3f0e50e628cef79cb7)
(br 3
(k 9 19 0x36d631be3acb9866ab62da344344eb0b30be504db5bc2826d8648ff11336c26c719566f89f57c0b49132c4608fb36c7f86694142cdf0df3941be588b5172758e353c43436ce50af96260c9e87e8c52166d9be9f86d8e50b799a3541fa588b91a2648ab0c11aa7d8a18f352caf9be1ca2d4eb4bc21a33420cc516d36653c418c53f4db018a5bcdf2e66d95f156c59633541466fa1618a6ccff05898a26a6a8d13941fe628529aa42cfb0318928fe3f4db15f226558728c919a7f819a558861350b38c434928c904d4a58fe494db246629d68783ac5c8ab32442c718a994121e6d99a34436c648eb1fe2acc51ca7784d8eb16b2be3acff24634c6a8528833841be3ac919fe20cf30f312e3acef05d4c5182758d115634c324698f325e7d86f81cc75a1e4bc8f36c37c759230db2464e46fa1e14337c398eb19297858c759b69f9660c292e14a614c11664fc4fd2336c708a79e6418fe0728e12d63f8ab43c97843cb78979d648cdb2cc1235bcb32be698ff06da7e7988784b1d66f8978ff0ff04b1d6979667d81668793f36c708df0fb48c53cf320c1b10f25e53c19243caf9be7f8e11e60fd324eb60c5a45656f04a9f62844d8c589b37d0f14f0e69786f9fe27a394ef163079142504db4fc30448d5905d0c1354db2ea62a162be12e1fc5a8c93fc918af87f1b69f8ef38cb7)
(br 227
(k 8 16 0x9286d98f13e60c5590b05c9062164d8ab1c6af9be08692553ccf2be0cf2be6f9363cc2f89f4fc18a21aa086d89b10628cfb2be6f84fcdf14336c9a9e60cd1a26f8cf394322564ada7e718678e31be2be9e8db3acff02c4c51826f8ab1661630990ea2c4a319e294609061be46c7e9666d8cd8ff15f1be2cd0d2da2be468cd21629e7e84947e9b62ac7f8fe71862862a364e4929d68786f9252ea52c4696d13d33433ce50366a788638cdb1567e8f33bc1fa6d8e125e21e678669e52861ccdf1fe29e79828cff0eb146978699be2f81be868d133c6a8679ca48c33c879730e648ceb12312e79850cdf1aa3cd0b26c246858b119e15d1fa5654f1fe25c7f0679fe0f848c3f0799be3ac4b99e4d9f619e2b23356f0fb1d63252f06dac63fc9195d3064bc36d352b24e50f2cc504ba8cd1ca43c43cb9a163f4ef057cdf53c53caf87f2f67f8ef38cb7)
(br 91
(k 9 19 0x2c648c758b331e878f30db1069f92f0f31d63847d8833fc1ca20cff16f53c2c62cd8f1e628ca993627e48c1e4799d634c8f0eb0a31e64d8ef1061fe26c3f25c4fc698971de37c878b31bc34c918be678758b1a1e3bc7f94f05654f37c9186f9fe1d67782acdf1d654d2f5bc2f0f360c2ba564a78399b63bd0f050d6329e6d8ff1e63bd3f0668e518aa08fb14f43cdf07329e698334df0cd3bc574668fd36c97ade85833ceb1a23341746685f37c7085ac919b958c7587e88db5a5654f0ab0fd5053f36c246322a0a7edd8b78c921e5ccd195328253d2f1fc21a2acff246334688d312f2be54cd50c51067088d9e61d6778514b49415bc26c36c729062cd0f0ff28a504df10f10636c758d31be48d5f0eb54c5bc759de13d1c2514779363ad2f09b1fe3146d86d91e57c48c518c516637c7789e9f99e1b32be6f90f08795f37cff2c638454cb195f12e5cc9190f3ac79b060eb1b67d8708eb0eb1b67d8398b1ad648c830eb24659a1e2c61f613cf99235bcdd8758ab57cff06ccdf1c27f8879d6978628d11c218a798879231fa6da7e3f8504aca1e4fc5bc4187da5e4fc5bd0f05489f20d4108317cdf0fb11e698505630e62c69f85f25e6d8f31533bd0b79c43c246106b5a1e3bc17c75a5e54c2e68791b57c3fc4949cac69fbce0831a22cc35486b22589750a12ba394869b6335ab15d2ea36cb68cd18431e5749893537e48cb5a1e0eb43c8d88d9beaf89189910627aaf8db4fc2366d8cd2b24fd4f17327e37c759a3286978fe01faa28fe20d6343c5cd2f2862d23266f92321ea783f8f312f2466d8991631fe4185f4fc1b3060ff29e6f93f2e618a0e52d6b194f2e641a1e29e3fc7da461f623ca79a685c4e11b2c648d4f1234fce3)
(k 9 20 0x19e192898628cf21a27ceb10b06790b1e6172648ab37c5993621a395130fd1ca2d4eb4bcb182ac598db0ab38d1305151b2fe718fb58c14a2acdf26c2cc6484e4b1314eb43c2be6f8f30be1c65fca1ac69f862850cc112f3948d9b617f14156cb32be0cd1a27556928aa18a337c2da6f8db06f886a19353cc2be9e92f0b336ca28c5286758ac8db19a1e637c7f38cff14b0b91462ac9b18a19a5bcff0831c6759de25e08993621e5199e09b102b494121e18a51a161064f826d0b21e559be06498a2ad0b13e7e820c43c679466f8d13fc0820ba3fcb918a2c43fca337cfb09a8a098a5a4a19fe3eca59532cc29e58c7da1e17c1fa17d0f63c0be1fc89a1e3ec9f0fd050a3644cdf57c20c2f8afa2697859862a8257c314609f6141314e53fc53c60a161532266f84792f3eccf36c16a236494c51254347299e27c3fcb3037cc51a224620ccf2c4284b336ceb04d94b15650454cfb37c50cad9fe7984d8648eb1f642c62ca79b6a9825e57cb113e6d8df20c31e64ca990b53c4d9463fc6cc7f96f3ccef79c2cc528b916f28a0e99f6b795b1d61fa8da5e25e28aa99de10b54c75c97a8644cb1a9e1fe26d3f5a43fc9f94f66c5587196a0cd1666d97564426c3ac7d92f3fc9f9e713f1d62acef5cc0ef3ac4d8cf4bc4bc7798353c9fa961be4d46094f27219e23652ce30a637d8f17372c1ca3ec431fec187e8e51d6978528df15638d0b43c29656ca7a1e4fca18f30eb1c6394ff48e27)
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
(br 75
(k 9 16 0xb99252a642c37ced85048598310d3ecdf1deb79fe1932d2c78438c18b337ca98ef2461452a6629d6b7a1e24643c54c7f86da465656f1591bec9864d1b63c1be3ad6f2bac1a9e1de38c8d838d3d28653dcb09e9be2a6878d68fd5bc5bcfaa72d885f57c13d394609251d687ac61c64d4a0836d3d29689953057c7d94b62cb19b644c1b67e85f9ca2d436cd13ac79844d5f28a2bea583167ea9642daf37d2f07e9b63246684f814a3058320c315131466d8ab0cd2f24c47d8628c114a334db13e3950b37d4f0d99b657c1b67e8d51ca57d0b2461b642c919f60c90fd24a6da9e718284fd11a42c978b713679a7e1820c519a8d92f272728c905aa3649449472a5e758628cd1b628c6ccc19666f8574b08df1f69e93f0c114a33472a7251437d4b38c2dcb693528a799fe06d95b1326bcc5aa617e2dc831e6648b483e99d26257d3d15f2a63ccad9fa668d107f90b5cc1faa094654c2a66d8bb15628c7fa961b642cba9f6628cd8e315642ce53bd87)
(br 91
(br 235
(k 9 19 0x17b2c634d5f03accf58d4f033c6d9d69790b10d0314c960c598cf246758cd1a27f84f4cd1fa7786d8668fd3bc7f94f46c69ade2822de5145bd411567f88d820cc91563ec598bf5bd2f0d5ad23eca295d53c4f43792526a34c6ace316938646c434eb50ca7abe6f8a095928a3847583247d86f0df2ccb19252b2c190b2463bd6f16128a64c778a28eb58d8f033c98a82514708eb58d2f0bb0eb0eb58c85afe1d6614b6ade63c3ac648b3644395232d2a98ed95330624634c2f0d320c7d8ef57c1d64c5912166246ad8353d0f10f10d1ca17cdf1fe19a394ef0d538c5bc3586a89e8a114f434cead21a226d9326287821ea793d28254cdf1ca8585d8df14643454c8693d64c989f61a25d4af9fe3267194a069a9e10f64c69a8a216a99be3fc54c4f4cd3bc354869c66085f94f0a78ef21e6492f18236d531831763247fac65cc718d33ac60ca986f8e50c93ac7da5e2827f8e32cc0a136cfd1fe1fe758fb1c69180fd53cb6af21aace9b64c48683aca79b336c514ca9b32da1bea7b066286cd1b3be38c36cd9a4676d5f4fd87)
(br 243
(k 9 17 0x54c7999237c54c799f614363d410fb42c1f6859230859db5049a94563c302c89732d21c2394598759f63bd7f54c17e2c6599fa1366f8a089aaa660ce110d10d27a57535123694eb18f3bd6f43c34a236b4ade075ade7da860a2ad62ac79ade42c5191b50491860cb310638491a1e7f842c7d9ca3bc394eb1aa2de6950d08d8ef1d6a0833cb343c7d9b624a36c6f8ef1ca4c82e6b18cf1fe3ed0f1be0aa4c4b9ade3bc834bc46c5fcb79d608e0bc3949b43c3b6a192324a7f8b992528677820c5508d982294488869d6a185f88734cdf57c27a698eb2a60d1294204399660fe608af86a8cd29426c26cd89cb2fea99822ccdf0db21648c989ca236494608c1975324eb1390df514514eb3850f05d5452be54cdf0833842c65f8b32163ec2f87d9826d85a8e524a384eb4bc434ae9752be1722fc648d12be3ad3d28a7f8668e51cb2a6334c10628db54ceb3bc3246cc1d62b8ff216c19613142cc2f8ae9d648cdb1df1df48d5f4fd87)
(br 259
(k 9 18 0xdb0c12d2628cd0fb28a5ac14128a7d9be3bc5ccbb0a937e759235bcff1af1f62cc28a324730e1192758648d51c236c59aa61de858ff1412b291ade0a91823349eafe18a708504d539475ac628a4e4a08759a635e2dec896954c504a993528a38475ac6c7a1e05f8fd1be3ad0f4f454cfb0a32c6b4836cd78eb58d4106dada1925a4598db1aa7e8b55141826f8a30e53acb1a8697864487a6a4941f6314eb21e294919fa18a4bca199a2b243c69454ade868918fb28a5a55d53c29e6f84f5693bcb98d314525e26ca796343c7f871818ca998f36c64a1e0db54cef1e63667f843d634bceb0eb10628c36c7289b1d687820d0f37c3f4bf05c9b637d411453fc3764bcc197e3064bd0d19aa794a0bf13d28251439a1e3ec519b634c2826d93528a24a3952f3ac43ca99be3cc3acb19453fc7196602cd412a66d9fa282759391fe918648df1ca075aba728798e30b31c6729fa354db21a1b3216798758b30919d63055d2da6d85a55d2da5e44954f60cc54fd87)
(br 195
(k 8 18 0x4f4698831c65fca980cd18ab187f3f4b30c89832dea093548c434c115f0d519a528a29830fb3625fd5330454cc589b2ccdf0b33066ac859531ab4d4505232627285149a98a394649d62722d2a28a09453ace143c1253acd98c136c5f8708eb17e3947d96160c48c6996d19a4c475b221b660c688cd1353046b4c185c9b6314929d619a42cc8a626fa9e0669914354124a07998a57d833229a9390c91a257c718649d69e83ac6f8e1314baa8a7f87e99d3261be2fc5089b43c34472a1627a64c5194f3ec33a4e49eb165d4ff14f2824f5850504a2b7e5bcdb1922a66cc4d9f63fcb30a29be608a98c92163fca2a620c91b67e8b51ca75a5e17530412a6099a3947e83146daa638ceb3bc1be648e31ca0b4941574e50f31c636653c719ca7e8d536c36642cf30791c21b33ac599fa5b4db1b31455e4b682de6d8d11ca9190f53c51437d4f2ed8331420cef8ff086b663fce306dada6cd2357d3f)
(k 9 16 0x15d16936cba8fd0b4a7a2fca08fd3345eca296b13d2ba3345f85ad432b24e4a29f615d19a2edbf5cc4f486a8248d6f0759c317637c62c629413ed6f63cff1412b2514708eb05999a3145586f8eb17f33a5d5452722da5ed4160c514a08ef42c3ad235bc574ba9af21a3f4c887787eade9e96911b5146245fc77a162cd3954c1fa3ac3f56f27aa29612720fd236b1a821e16bc6bcc2b225a55363d0f04f56f46c77858d412a65bc1fab79252fc33cfb3ac518a29432826ac8d81d6a19451fa7dade6f8395732721733f49ea8a584a0819a6da82514514e11d6b183ecdb1ca3ad5343d2f06490f0cd19e6f83450f3947186f9de0879a638cb1ad221a2e4a136c37c719fe9e85d50f0fd30a4c53d4d458cd78ef1fe43c91a720df0879b6fab0676c58d731a6a083ac779231feb7872c77ad2156988869d66f8d323658d4357c3ec2be3ed353148d862a8a1be38c70863caf9be1f6979d60fb2fca50e548cfd0c525e246a19313345fc33c9795964c504c19235bc6b4b495934a87a1a3265fcc2989199312c19595754f)
)
)
)
)
(k 9 16 0x24a5ad831f6398574549b6264868b589916d36d253cc3cc859350b48fd3266d8cd294608334c54c461444c85ab630442d3103aa1a3f4719d6af87590b0284bf1366285749297e27cdb3cc3ec4d90b28cafa7e6f823c2fa461b4528bf0c91ad38e44cdb0d518a3c853db53121aa325316c4df0d11aa27e28cdb18a7d81826d8b10d142d3d15d1faa294f0d54c4e304fcbf1a628c669b6156859ca0c113f2fe5f8529766d89f09fa4a918b13ac1c61762fc869852266d94a31418a3947e9b657d3f11b28a54c9a9253ace143c3043065187337c5585751b182494bf19a24a3942f85c8a11a23246694a21e52c649821ca17e5283594224a4f9d66d8729410989ca9e8b51732b657498a1a335750df17614b1766f92527271875ac61ca3ad2357cff0869be3ac728859311d6ba809b44c3255379c9f9be1fa37ceb57d2f0eb0eb3ecd88b48cea7a28c9899a0628bf1b451a7e192759fa0ff5cc5186b1c6156858d3394ef)
)
)
)
)
)
)
)
)
)
(br 110
(br 98
(k 8 18 0x1831d60ccb592336cb3851a164344f8574c49432d644c8d8264439f646c7585b91b2953f36c3ac519132167098e031ca507921c3a8993f4434758cd3043ec4c9460ea29475a366d85d8eb32428ce100f27e9b617628cfb60c36ceb2dd0f050c14a35afe6acfd36c36cd345c6648d89b16e53c13f31cbb91746c4e4b73127099e08a1450f21142888d21c2722e99a0f2614a533c1464b8a70a921cc916721645c4f96e6f85b8db1be35619a19e51a3615937aa194128a5b82d2a194b28af089fa366fb3a15621c4d850c6b36c254b70b73ac4684f9be608a18df1b629e23452ace56c33c758549be28d4b624ff)
(br 109
(k 9 23 0x28605f33a3896e46c490b70f40925b91b624ae8cd0248d30548491f431c872dc2169793f0cc8491f443a86608388d346c9cb1a0f6368ba0638920872ba38c3e98e3ac5387a5b8ab1660e616eae84387a1b418e3dd6b694c126433a3885d03886d0ba0f4c114607a4ca860710da1741e98228d0b3242dc2dd39312708434fd2ba0698627e8b391728653c073204869fa1c415d390ba638978572fe1c4a189c9c64b87a15d3f4792dc3682dc574869fa0c43898e09916e638fe1fa368699465584f84fa1e59821ca78a721e7e82693264842c16eb59d30c55d05b90b574ea85d2540660ac2390b31c3a27e94321663c9f1b4c11d4304388a30712a428d0b0218399eeb5836b0a1c4990c93840da17c389fa28c4c84c89c8731562646110d3727e8574fd30a264791b91fa758a3052174b70399ee43cb30b33241062cc5584317c3e887304750940610956b0ab1b46081bcd78b316e2687b8b727e43d6b262ae82a4c71a630414e6e5ad16e152648e105a2644f48dad6d28c4838939312dcbaa27e0f721e3a8995ad5d1391996243886987dad64cb1a4a8cf0d40559a912ad286d2ba3a83fd4312e38c3e87b17627c5d3041d4558b3264450c104b8da0b71f427e8d97326243879174a90b20a307b0c45d03134a60939254ae8ea8590aead64a9323842ac4c85d2040da03e8d612d9912a2e9821a52da608b3264455143f416f0710f243440b26a191b0d2875254438793aa312c2a725b84084094125e5b8790ab12e3890b2641952c60c53d204ea80b4ca8b2c28a194f12e869fa638b301888121a5acb723667812a50cc28f23883d09505d0f589045c878f712e868c21ee1883329e87a409fa0c23f5392ec173236b59b9053204fd334a5)
(br 76
(k 8 16 0x4a92f0fd0610f2204379be4bca531c0813f4c7143182718df2dc1023ec731364c44b92f1825a8b588107d26c1b41062cc4d8c21284d0f71c62dc3f4a70f4044c11d41b45ad450d43ec468a295d07a5b85ba162367185b88d3ac950b31166147e87ea1a254a532437c558c734c0cc902254a531c0612cc4b8b53dc4e48d9c6102514609be5b821c2d4a2902254b734d1707d0c71662288116e1ee37c8684d8b71026143d0f25282dc85a5e1c69c86d2d4cf)
(br 197
(k 8 15 0x29e2546f9762cc604b385aad618c2589534c564e30609be38c6686085196f4bc6f8e303516a254d32dc37c668e312a52a160b71eeb782587b96e4f94f21e0624344089c8fd0632941e8250a18a5204868fa0d4b70a796a519760f72948d8a3334e10df0e31be1d4b70b6b325740a31069796e3ac7185a5432fe16eb59853dc950559ee43c718eb1be3a98210f2d6cc8f732a5742dc758d28cd28a574a59ee332574a5a1e4a84f91b0e252b3a16e3ac6f8f70b70fe1664b8eb0559026f8ea1ee3ac6f94a7e9922e63dcde86d0a567422e27c7512a60860973236669fe06d0fa2a48d1993222e8469c202e86a4e4df1140df1e44b8e22a652d8919a2f62dd390cd46ca50a32960a352cb593127a16ea9b120ba25e5189f14a2dd392d4cf)
(k 9 17 0x12f31c5387d1c609527c0ab26cc71d4408558eb234ff1a633409f1ac5392a3f43a9922d41d49c89f3843242e82ea720ba5a99e0ea2940bb3f25b96a1be528754bc0ea5b8c91c229453c7f946a183855d0da1741666f88a2a407f902234b70ff46c492542343894ace81a6a194f2ba5b8b790b27e3fde307537c1be5b97d1fe2951b6243b6294df2c638c21e4bc7b96e0f62dca338491811b1d45a9f92dc7098e7f85d9f916a2dc2dca533d3908d0ba1525acc90d313607907a7e4b73849190b06f90b1ee184b714e648ea09f204fc8a993f29e5b85d2d41665d8c9294fd08b90f29e5b853cb727c6f85ba1611b2864bca780d6f1a72624ff2dc31214654d392dc8d81d45a96e5f4fd384c70e1334528384b516e2944e4c49be6783a8a503dc3096e29c7514a7e9930786489f0e30b70c75acc29924a825e5b8e32550b04685d2b2dc8878c918eb5a8a087ad67e49515212a10eb584d3243516a6090615619a26ca3045ccf46c7b9431ec6f83a89b19a7e83a8a5064c9f96ed79732622a486a5e092434a28a9146a185b8a7bc637c38452a36c481ee5b87da5e45ce10e119a7f8528b716a67a720439be2280924e42e8fa5b92a07a3246694ace84695d07087306a5b8b31d425e709172d42ec6494a7e9062b812f0f5171fe6389f1391b4574c90c28621172346d3041fe3721d4c28816bc3fc5d83d174b70b72ba304c285d3243fce10c90c713e3886688d13e9c829cc93046d2542dc45c7fa721c4574c90e30c91564e4a30ff092668bb0710c68e2624ae8ab2721747d2dc9515c1396a4ca9917542dc38539575450e10950a30bb50cac9531315bc9fa5e514b704389f17413e2e95227e52cdeb0ac485dc7b12f1fe1d4a313e05d1fe144950572a4b74e412a5b9825a8c290d0c28831be5b8f25145a83885ba1a31ac2b3a30a43589295cd)
)
)
)
)
(br 102
(br 134
(k 8 21 0x17e22e18f48c5996918205f43ca5a2e61c970c11172ac8716710e5ac9f14e24653ca198e0aa29461d4b16718e87a5e14f27a50cc729634cf336c67852d433265b4ff0a199d4c44941cb2a6b58815a421c4097334ca594150c174166408a1b2a2ac2046087b2941545d0d3495693f4b69b67b8be9412963f44c45c84f9826d81ac9f3fc53ccf087bb63b6438a31fa10e124608fd154304450ff1e633d2532436c678c91ec0f7304368ca0a71ee53c8b8caae87b8929432da2e88a2d25d5310c9144ab0a917e1315d46a4fd2b22a8b49671ee33d2520436c7988989b1e618e1886525c40860a62529be1822967b8c70c9102152204598c1154529be17b52ca085d4dd9535a5432da7980cca516212e64cb3852ca7ad27b8a70a531cdb3f4e312f1be3141028b95b2ee3246388714b21e2ec718f30db0ce3cc6b1025cca5015ca510e358812e6329fa19350c5dd4b494e1)
(k 9 21 0xbd97f2d6ae88d8f725411b28c36c699e64bc7b8649becc843c408c934c2495f57454aea1be3dc3fc6d8df2f63dd4b10b23623c6f45d55b2ba2a4df1ee87837c70ab61c634cccaeeafa721753245484bcc9254168324f314443c550551b61c63ccbd92a5298227a53c5b46292328634c0ba53cd30b15b4f736c18716730e33d392eaad95d2de0cf4e4b6aa64bc65cbda9653d0f04e567564648db29e6987f95b2baaf8a58c391a3ba52ca98afa9eae8815a4df0f315f2a64bca78878f716aa599e08797719e46d4b2a653ca1973664a5033cf752c699660c52ba9c93d29657d5b3841b333c4f8418f730e6d8c39e6a595f0c59b35a463aa607959320c7998752d4f14b1ee34d433bd250c72d257cbb8c10879b6918c084bd4321e56ca7b32302aebea12350c9e95b65415656c448c16a49286d8bb9565481b4c11520ef21d5b0d348cc905a18b2be2a4c91c63cc8d0c922e22e0c421cab1526d9022d256cea9c23280ca1f5e56a40e82d632491b32a086d9231920e9396749286da7a05d3cc9190b05a4cc8b314e448972c4609b638417d78c2e9e63848d0a18ef6746f96d14e754c91b427c3248d10e2c8648b496d0bb0da649de48c7b8e32162ba296ce93d10f22e3dd2309f14622e6f9666d837c9c99925e599c2408aa0f72d256caf9c22c4b50764b490e1ec609b60ef0f6ad89706d36c0da6da46588304db2ac0ba799231562898a01e11829e99154d0f163504a184096b45c43d4f36c5f80810ca1648f5a46085d36cf70db23679811e5d53d33a46d0f28653ce308311e1062a61480925c5048137d99294fd)
)
(br 90
(k 8 20 0x1e62046998e4bc4f8eb14b17d3dc638d30ff1522eca59bd0fb296c0845cf88bb9fea5833c8f0529d65babe2ec638d30b71a6ac82dc8bb9631c69b029c8369bd169615894f425e368c70a58d6abe67a4a3e81f65bcff17d3dca5a4a1fe635394d407f92f6b53d4e545008f6bd2f1627589ea16af8f714f29645c27c638e322eaf97e11754ca194f2b657cd33f4e10a5850cfb2be2be8b94b1173dd3d1fa71854ca194f19e4e4f31d61e60ba1b4cf13e7b9a660845d3505145d33ceb1390c7494a29c23f4c5)
(br 98
(br 126
(k 9 22 0x18509f2dc4c8b103d92e2fc10625c751566380c43caba4342c96e0b720c4787b0b42d6048c2a1a134574651852d20745518505d744ba82e92330a269522ba08db725495d304310b22463c89f9850b27842d21c6146093f264024869450519063685b8df1ecb102a63ec2925c608832d63683c8608b10f236b0a0df12e5cd412a612e2fcb991752d0d29452c878c117530a4343c94a489b630e0cb92e2ec5195359cc388743c5386d8870a53ec0a30ae399b62fd0b37c5b99203267d8a32d2a7a7e15d48c8714f294c705054f10e9f96e29e8b86388b8da296296c494a1b32b6439171ecdf3cc4fc3d89722e02e96e4b87b1922640a91744c8650aa1649717d09f65c2a8651326090e244db3bc0872866d8f3132608b119209f45c23d0f48c6f9a6041b2e0993bca717e2824393f17314f27ea08d32a6639b61ec2e64fccb8632c654cdb2dc16e9f8c948c10e638c91a60a799736d3f2dc22c72d4137cba94b3cceb)
(br 134
(k 8 19 0x1691fe63a860c750cc104c44ba1e4f82968796934a5287b0fb286609311691534c51336c14a30460c5195343cdb2dc52ca99432268b8c193528252c25c608b78c12966d84b936a18ce989262519fe6f84d487889a825649f97537ccf044d3115330443ca099e18233c4fa2e6f9a616f31cae94b0c145c5744c45fad227e5bcb4a822d218721c8baba72d4b37c5743ecb3838a826f99e3662de5754f22e699e61e61be60d3f2a65d41fe6f8f352c3cc3ccea9992654115929629e3fca59b634cbba8675857452cae95926ace97313f50c7114b0f21b4159664ca8aaea8d69595cc664be99d2b2aea4a28637c6d913624e1)
(k 9 21 0xdf2de59d4b29e197152a58df0ef1b663c56c4c5672de6faea1b337d7f037d9d664b7ad60db17e6f836cdf52cb78a9304077a2ebc9671f6cca72a29851390a09694fc20ccf0cf2c460c518b10e25b827c588ba162368a21671f643c858ba1c4c914b0d310e52c5f9b62dcc10a996f2b26795b4e44c9be08ba365ac5d1620cf1b68d8acad6609393bc2362dc778ba1be4c83a89916e608779774e4eb06f8e21e15e4aca727087786d9be384798eb10e61c1c2678eb1e648d770518f337d6714b0639691822edb32c66d8604bc98936ceb059c41b6671cdb37c36c3696b3842ec758a30a5bc25e4dead264a7e0c133c79ab218948c6496917715f604c48cbad20f3159754878679d657d812d21d61fcc3b12e68c18519e61beb3bcaa5a9e54c402c4837c37d3f59cacbc25f5394955d19910f24659c778cf0e117733c7583857756491833c75c2264a962b25f4e6a72ae8c49592f24e5d50ff19e08d8fb3045199e19e45cd33bc2b209ccf1920a51828b8da0cf2a642d5d19746c46d1722c3245b9de6f85d84906d2b225539385452341672fa368ba272ac82e648d432de27e43d4f2a65646d6b416264c9c8c11e13725bc36cc16b46d5140ab50c075192188710f5bd0778eb173675b91672e643c64b32a28ba549855b40d32f65bd4527219e1fe45c6d94f28c92a966f8698c70ab192398699227781beb3a965ecad9e624a0a333cad867a4a05d34ca598277852caf99e1465d53111719242d5b37c44c2de91833ca352c61cb79a6a787d96f3bc48c6989b29e5fd173cd5d04949c94631ccf052ccf45c638da294e10c38778bf246b798e246518cc854cdf1c23693943cbd89195f21eea89cac616729e4e44c467a1e3247d9be1b64e4ef15b385455b418229418256d5d3124f813645ccf182ae845ccf1173cd8922cdf12a0518f333c64a9643cef23535)
)
)
(br 126
(br 92
(k 7 15 0x13f2b60fe528970294bb1167b8bf0972dceb0a33ccc918214a27c2ce4fcfb37c12f294eb57c1ccbf0b114a9198e1e60651024d4c91f4ef0458df3cc779a61de3dc4d45296931c5f9c60f316e638bf16709eb0a4d4408a33245f9be34d0b)
(br 96
(k 9 19 0x6d30a7b95f29e2365a52f31c614bb0af9752a4b70b9b0a5f8639b909a1ee26a2a432a1e3594b1f618e372439920834d43285a13d154a59350da4c82dc4f86212e45c26bda74cb584f42e8ab2460ba5ba7e18e9784b98f10e879172a4d68879171531ee50caf94f4949ea6a07449f25e4187d9322acc722e368ea28657c50ca990f5acdc8175b952c43c33a1949293e45c7950b6e448c334d44f4312879734d426ac096952d8527e13e2643e87b10610c638bf22e1d46d294db1352ba5b47d9a92d210e6483dd4b27e2962de296cb92e2dc8b95219722e2187f2de3dd351d4332d799d312614990da0da5dc438bf14e17e18cb73ac25e3e86d31cef0638fa0b6b723e8ef03f8ea3bc5f8c70cc21c4b8598ef1d47b36c0666d8bf21e5589194526a2464d4798ea5b86d84fc5f9b657c332942dc7d91a0db14a2dd3f06d05d11a54a1e12e5fa1671829cab13e27a2d64f8c920c1cc991221b63dc9e9255741b692843da54f535018cf716e7995f1c643c54cef234d3)
(br 88
(k 7 15 0x87a6a434a08878da638bb0710621b425cdf06d052759921c621c418afa821175dc27c3f8f72ee598869d656cd30759be1745183d04a2da2a84fda92f24955d19124a4f5350a71de3dc4b8df0c712e3bca0843cdb4f4811b436d0d3247507596e3dc1543a8a50a327a4950d1562ee9a98e08314a638ef14e0551b49a8a537c20437c6d3acc91f415b27e1b4529be0da7599245c8d)
(k 9 21 0x5b8aa4d44fc199352ae96ea093531c2dc1b637d356f4a280a221d993524086f8ba9915a4b69a94349a8aa10f1663dcdb1163bc6f86a648c582b8732ee2ee1cd171432a628c7b9be5986d92f27e43c36ca716663820c7d8f318e5187f2be14e1ec599b63bc21e9195f29e3bcd30c705f2047787b37c0be6d8ef10b10228c308ef2dc1ccb325c2ea4f40b325c814bc3d96e759923a828c3e8eb324698ca06a4d45988b97718e6983cc918d331c36c9713e06a0c7204750ca55837c3d8651f4c28d329cc91b414612cb30598d31e621ce11de13f1163d86d2b66f82644195f2ec698b31161b4439d66491a2fc0b313d1b4f71be488538f722e57c3ac204a096e0a5922205851d6504f706b1026151736cbb1161892365ccb1abe2a638c644a796927e514db12f1c6afa1e0b9b368684bd0d1f48da826386d8bf07103083fb966d8d66383848f0fa1545d87f3dc36c0fe6d98e1c27bae646c30a155ed0538522a6c29d51b430a878f74d40a50d25c12e63c439b67988b08710630a6545906e48f0fa638b318122c6d3ac31c36853819a6a26c54c79b0a27c61c419531368692e6f9925284d42dc4d0e20e65dc318ab16e05f2ac5b8a721c37d350d40b343cdb1e63bc42c7987b1791f6504afa7e6f84bcb71362ea599d63a821c6f8eb0d41b62dc9724608126ceb1d45d036c5992e29c7504a36805720cafa7e204df16616e7591a14e3299210b25c368a187d50895d37a3a86d28a5053f30a6d89794f1be79829e198a093f0fa978ea25e5d5253ac28a5cc92a5e778c8875abe25e36d0f19116b4f4a2a827098e2fca9)
)
)
)
(k 9 21 0xf289a9855f430a1ee3693536c5a4b18b72be3dc9a99e9e88d91a1b633ceb0f718e18d2ec3687b92f31c7d18137a4d4bd8c74f4469c21be614ea96226a5c81be26accaea3ac70a7a2347545532427c20c5b97532452c2dcfb10f26252cf707d0661c41c45b9231a643c6b0f70e6268bb17427a43cc124a14e12f2d6205691467b8ff50c43d3514317e29d5f324db0c71463049a852c9913f29e3fc5b9533254338c0aa09a2e83336c719d602e93e33c33c6d30427e4d4929020aa4586d0439cb2d22d27b85996e358bd96927ec487d94b574c137c1b44c83686f8b703a34d43324304cf0419821825b84399e799c61fe38c16e9e92533ceb23410e4fca595d37c28cf313d3ac14338cb725404bcb7174550ca608c8a4a13f1fe18e2dd432ea7192a6495218e12e18725c98b3a694df04c4c7106ce9352f679850c0d0451b4990df1e65ecb4a4a2a64949793d06118ea1858c63a862de5b9f61433dd4b031cfb4c4878970f70fe16f3ed432966d83f8bb2dc50d1702e94b50cff37c2fca589a8f727a0fb2e6b792350c4d54b36cf30fb21e57c6348796727aa98af8b70b726a43d5327a6d99e1233cc929431731bea59d612e0b74fcdf2a61172546f93d0ff16e3dc4ca7e246bda8643c5a47dac652ce3304a505526a294468211a632a5d4c2a4a1432d23dc2ce21c6b12e5754b17e6f8c712a2be0b726450c174b729412a7baa67d86395d48c4d54b36c13524a6791a699825c83cc9792a49431ca52c409e638790b99a52dc7994a37c0a553d3512f2bea181adcd1f657d3f1d51b62fd4b1020e62a42eca5296b98368c72b26355d49431c5f843ccf12f31c5f94ac489e89e8df10f1a65bc950aa625692965746241b54b2ba92b3a12533c07a1c4a73248d064a4a1082ee29ccf192494438aa194493850d)
)
)
)
)
)
)
(br 38
(br 66
(br 110
(br 95
(br 98
(k 6 16 0x2162648b8871526f89f19210e34c1a9b633c1362a4cf1b6144389ca1b614606c5a8a91924d9fe0a93242a4649b67581fe468d615c6481ac3f96e5189f11b13e10e3acc92a4730a31d636ce10e113e304cd)
(br 134
(k 6 12 0x1fa4bc6a42a59135ab1825d2f754675692baa08c12b21361235dcb389738c354f71d637d3f06d9fa3046f8a31fe1ca3847f8a34bd4b)
(br 179
(k 8 19 0x3846789f11222c1922f84128c20497045c878f75ec8592f5dc294c88528c90d54f1892167f81fe5b9bb0ae1bca91463843fcc913e399060a32a46683fc9794642c4399234c4bccf0649ee6a81c63fca3324698871be42cb70b70f621c6a96a25e0a29cb104a9182334b70ff0da21cc91aa5983f4c90be5649717b312272354e31be46c4bc6fa161fe354b3295b709799e2dc28c8d8b09eebd8398ff11610438cc908a70852cc925e45cfd1410c114a6a8c937c0e3514a7a1e14a6fa1606a96642c6f8be0e15acd99231aa399a6c583f4608df324c48d521633c38c6a8c914b33c87025e648cf2a57b21652932053cb734d1725e2366f8cf2163fd5f0859c328a06b2ba438c925e6ad0f2960e316643a3634ca918211b2166492e23628a29646c7192321ca79fa34c60932026497b126cc85a1e54897294db)
(k 9 22 0x45d4b19153ca293d06d8c917c2a4518c91ee398cd3f42e66d86fd4b28a3359d13d6252f1893542946b4af98934ab1a722e65fcc496108d9522944bd73146a5836c7e860b129eaba27aac8d69dd2d60fd2f6979176f46a47eaba5a54108d12f37a5285b8f722eb1a72139169372b597f32a6453d3b26a5451730d13325746f91760cdd9690a9236c8826c5496e1e32dc52a1610e26c8d99e1d661ce39b69f851854973514af95b4bc22e858e15642dc2dc990b737e574a91452d2528cd50422e3fd1b1323047e8d51be28d4b0d11822a4294668a90ba4398f4e59d0b70eb5dc7b871923146a58c294b2c2ac8bd95f2ba5a4df94b19aa08528ac90e63d390a90db10e42d735141852d2574afa7a1612c66f52f1fea08879950df674d49d9514b70eb19e38c85aee0a2a1eb590b2f657ca58df2c68b8b98a2b0e5bc9186fa967bb16fb8b18a293943c514aca5e33a6dd5f16f4fc5acac93927a52c2d252c9c93d62d5f0db4bd1713d27224663d4b27e7bbca25e42c0d31c654a8a4384f4af9fe43c5bcb195f4bc3fc8799d4e4ac838c858a36dd3f2dc1634bc9f9d60eb2c65b8973fc9187e93f38caf90b1a6bb86754527a52c2d252c9eb16af9770b19b61cd2f45dd31ac13d30a2f8cd0c91ccfd18130a625393b235417c4385b8a293f38c858419a60e12dc679160be4c8458e31a6439522be36c8b85b94b27e918d326c38c608d51a2234698c925c1c61c4b1a722e658d2f1aa528264d31d642c9796a35b5e18b3acb59231a60eb312394b70c91aa7e8d39a606b1c63250f1824b9b613f10e718d342c6784b8648730fd09914a3f4db2dcbd9d639467a5e0d12dcdf01522090b5049e854a8a1465bc459065b8304648832dc8592e7f856c7f8df4f458d4516334ca094b06985b9be4c8cd1527e90b45c514a084fc1ec4f8e67e9590b74f46094b3245acb097b282624ff13d0ff4e4cf3dcb3)
)
)
)
(br 91
(br 98
(k 7 15 0x6a93f1925043846091627c22cc38de8f222659cd6b52334236ce8411820df1669f9451e466889ad26043116719a305315742641925983b0ae758979fe22c4f8cf5c41f6182285692ba6f87f9d643c0f2284609fe48c75a7e86836c7f89798721a7d94619d27e3586488d1325988b21a758b519d0f2668b20fa1d44688585985d0b297846b3a5180cc5d0d62c2c388d26ce5)
(br 109
(k 7 16 0x392a44b87510210d304438d32641434e4b895d3dc694322614c49ee42d634bc50c38c918a1286a7a7e5184bc609361cc4396330246cae8312c0aa6694b789eabe132aea720d78e242c1db5fcf72cccb93621c4bd634fc2854f43c43421e45caf85d4f4574afa8253ca11322a46a9fa0a54bc294d11a6332264fd1913541991525089934c6a8ba2e26091351427251487942264a795f112304eb)
(br 175
(k 6 12 0x9c95d0fd4fcbd8698b486f88b3ec758d36cc1fa38cb099245c4c4d361c3ec759829e820ca79532867d873081152304eb4bc17b37d1b06b34c7f99a29e57437c678d31aa585411614f513)
(br 76
(k 7 15 0x7f38ca90302f19461f47d8e32a48314226c13e4fc9790f1f61f45917138c5496633a3f412e9e97b0f725e75875a1e598508fd28c4bc9f8df12f2de7d8a326c8101168688128cf7086a1e6147d8a09026f84196a1c61025c4719665499e0fa2cc8698221e1642e863087945204719663acd3)
(br 197
(k 9 21 0x21e34cc38fd4e47596954c4e5591175143354109ead62de45d392fe4bc5fc9894527abd86a9fa272c4ac60cf0f72ccfb0f728253cd31632a691b7609ca7a675592620b19a26a8e10e345d4512353da50ff0689467d8731c62c269a16039a5e5854f09b1616a4ee8c14f425e7590b0a333d413243dc2c6e3a1e3fc3dca087fa7a272acade69c27287aee2de5dc1cc67531312e391b4bc13633452a7a674d493102e8fa0ba4ba8a2264bd41012e68ad26f8d350c33cef92f54d970344728a942c4f47919a1a24d8a296344cdf01e9872826f87f16a7f8979f61fe58ce3058d0f2f6ac84f5391faa2859a867b84f47b8e61ee669a6d7811327ac39be1a6678ac93d28242d6f45cbb842c549be0b321a2a5731367b87b96f3ec8da5e2b24f48d89e94319a33ca316a7f8be1712e6a29612b264491837d452baa0897aa61fe2263fcb34e56712f30e43c17c309460cc3c8608fd1c2324cd1d92626243dd431892363ddbb0c11ca3450b1922e96153c830a7a1e3ac6984bc85a865641fd4f5bc4bca994f61c50cb48fd6045044bd4321ebd8bd8c096f53c9e94346c1d53527ea7a504a7aba11b0d10e32a59d33c564c89c23f4322689aaa2828c7b8d334472811a518b51a6688e515238a722b83f9450fa1d5174a288314527a4e43fc9b0e6469a21c64486f89721e6a8eb043cd53526886894f4344581b87f21e3ac9f1674f45ec878eb0ba5498207215d37c8933441)
(k 9 22 0x2cc4583b1c61ec358434719462f8359451cc13c3e90f0f622cc119a2241f44f421e3585f1466885999e46868839112708812a40d486f0e25188b344c296a0ba6086f8cd18c728b307e96628cc90d12341464f4bd858c6b07e2c81906a96642d7306225cd106f85a8df5649e9a23888929421a182398511fe0e6648370fa294b32842348582125e28c7081f4399fa5ec3c8a30c664846863304699520b0831294d1072104308710f228418ca90a32c2648458508ba03d2d4750720ba18c28ca113626225c9f32417c8d1ca248548cd18234d1b14f2b2504a18388d11250d09b1463241828b8c92826f84f8df12f344609f634c3b06086b0a513628c971ad5ccd130a0f71f65189f1a62c8468c1434d50a2a9e59c2f64fd6b1fa46d690f748ce378c504a787b85296610f2827b8e30c93fc9f5c433446cc9116ae850cdf10f1fab78a1af65750d0398ff2346149e87932452952395f920c2de2ba6f8d371c54c37c634341d86490b25e3fc8795239459c8b11b09f28c728a91a627e5bc718d32f68585288919a1e4508a937c37c3f89f8df15d344a31231c65bca923664bc609f94643c7f9a22a44590b1a6b983fc1b97b29e29e3fc398c93dc2a4359be518324f71be2f91b0df14f28c1b87322c10b07fa7a3885134446c89102528a28708518e20bc859a25a8c91427d86f8a313f1fcbd91b03f8c7b0e48cd11927b9c60f71523985f2ce698eb6dc57)
)
)
)
)
)
(br 96
(k 6 12 0x45d2f2cc0e67b92f12e17c5993e0de21e132175451364b826d068973dcac9452ba3ac9f36c26ca28a906da8648c988eb0c52861ee988ea4f89895d12e469fe1432cc43c7b8df25cc9)
(k 9 19 0xb19611023025c55d3dc2e2ae94327cdb23628627cff09f4bc2622943fc4f9467b8688a10d6439be0f710e25e509463ec6d91b33c43c1ac7f9be146679360df20c20c9f2160f70a94bca50ea6d87b8a5a2e3942461bc4110d2461bc990e32944f443ca289e842a99bb204a904094b14a3fc5ad2f3dd7b0e542ccf12e14a2c61fe4fca09ee5186794307f9525840db2c63fae63aea5a867b87b90b25d2f075977152584b39fe4bc8797b46c28c4692f0f61f41fc146a992343c36d3f25e43810e3f96f36c049204874bceb0de09e9027b93e0a993f25ec28979ef2a64087d3dc8d90b12f12f5bcae9d64b9fa6483a9670fe28c9c85191b43c2281244f86f21c27c339364c8d10f70e654861c3a8993f5171171ee37ccf05148743d0b34c3160b89b648cfd43c9919e1430379fa50c5f2644d95937c35a8789f19e164b589b1be6987106fa965eca18f21c637c8b94a0e325cc9354b3061cf714643cdb19e54c43c438f713f09f9023525ad5d2e67b82a6409ee5dc30e40a5e4b91b2167e9920f71be36d430a342ca533443c0de1ecb337c1161446a8b328ccf1fe0878ea4b8ff0f590e33a15cff28c679b604350f36c8719e033d131f643a1a6f87d1d64c80ff2cca32347100fb164db21ca31360a59d6354b30a325e584ff25c3f4ae93e33c21cdf3241fc43859c871fe678eb2ee70806e3349710d21c679b634c6f8679165081363fc8d8b321c1749f36c1be1ac4d8ae1947f99e05093627c2cc1d8570e636c4d8f2439925498a1a210e3ec4b8b322645c3dc708384a315c59a5e12e28c651fe0b321c4b91746c08728c8b89f38422c4ba162ccd533c31e6783f44c93e3388588599e4b846c9c87f12e6789f45c28c709ee3fce31d610e2644f9230d542c117624b9a7246ccf34cb5)
)
)
)
(br 102
(br 90
(k 6 15 0x48c9ea7e52c24a3cd0b043c9f62c47abe2be52d4322e7191b1172e66985b4a58d319e12a34ca0a7a799ee0b72be2fc67b5a664124d10ad9a20f317e22d3f6b573384988d503cd713545c4e309f384fd)
(br 126
(k 9 19 0x36cef22e48c7b94238c09713e23cc91627b8d51c613d36cdf2cc11736cb13141ee6a8e12fc384b496e09f1be6d8e31c22fc4d88a0b935443cb59172c42fce11171ee384798b095329e6996e052ca79a68b8e33cc5ba4609f2c6588c88ea162ad88b854cc392ea596348c48cb736d0d06f8f724623c23c4fc971a648c359b638d9914114109e89750491b321e4db2162de4fcc92cc2cc4d92321a5b8b92040b4b6653cafb065bc2c65dcafa7a62cf89e51935a5dd041bb2cab323165ccbb8bb9461929e857d8b0ef1be9e9d9296b4995674ea8166648813e22ee62d694f45a444851969296fab3ad28ee93910d18ad285dd4b27eceaf26041de204599920f73cd2317f2e637c23cce8972b658837c4b962629b61955044087f2dc1be3bcb11c22823bcb722415b36c3a8e175432857cbbbaa64864b3a36b52ae83245b9e63142e41e69f9692dc699de0ca97f146a0832a9fada494c9025992979172cc654de96e0f21743298a6d836cb138d71)
(br 135
(k 8 15 0x2dc648bf1ee2cc35e3f9c609b324719de9f95309f1c60b11826d923166294830afacea98d152c0bf14a19e629c2216779421953904e48d8c138c5b82dcc917e7792a17f6a4b4816e2a9a56a4b4b3a0816a5750ce96932450975302929395741be34c7b96e6445885b8bf3fc6d9a29e8af9530b7182314a999e0cf18a1be5b9462c4699c205b8c52cca794b37c688bf3fc2c4a08cf12f2dc1025988914a2825b8a78a5304df36c2dcb69ee14a36c588439c271a1a0b337c718e13544f42c45bb3a5e46a8694698ef28c2fc6996e0d3224b307096e33c59897314588a21aa1aa384588a2c8813d2fca5204418b318a18a18a384830b334c77962a084fca999d1361b64a93d2dc1bd36c6798a5ecaf8e11a638cb11e4e5)
(k 9 21 0x37cb71b61d4b9112385410b33244949e8798ef0c52da3cca186288f3bcb10b320437c779720df2c6869421de33c628ca0b31de284588a525c8306290d2dc7f8a52fc1be9e992a08326a093145cbb8bb9de53cd306f8e134a50c7794203fcb11a2564c51664b9061173847797e19e1e633cb3ab65dcd31431c264a961430c51451727e2fc1b63553f1a62ba8b9e63fd2301b68b8ad92f37c3288317e3854158c4f427a314b1172328779062fd4b0f348c64b6251821cf32262cc718e104b9be354708f31de20d41087146354708929c62ccc90f31c69185aca18aea4a3054f18b12553caf9de69862827d0b0b1314df1aa2be42ce506f96b4f457d3f38c21638cbf1927086f89f9e613e7184b9467784c4cea8254c42d3d34d87018a5f9a27989f8a33846542be4b9fe09720ccf38c3140f325cbf19ea587309728cef03053d3bcaf8d534d771791de1b334a384f32169f84095d4f42866745f95d37c37c6a99d4fc4f5630ae9be354778b11ca41a8212e3cc2044589f37c792be21637cb18a31aa384c909f9e63552314f34cb7028cff14a2de58cb70b71aa59a822b25ac505630d12bea597e13d29eb594314129e4f4a195f2dcd30254d33541a650de3226574f314338d2345d6909f96e45c314ba8e11de19e3fc7b93d1de0ff19e46c811c2728d52fc3849e8ef1aa32817e869be354728f71e40e12dc5297e41a820b493119ea0a2617e8588b9c6af827a5f88b17233cf30f726c17e8b9460ce3dce31660a13dc6f9691e40f35cc77b661eeac906a5817133c60a2e3dd8f06898745c3bcb790b5056b08ba821e4b486fabe5b9a60b72c633d172163fc19c8b9c63dd230e311b09f37c698e12dc1e6a5879ae67b8d53257b)
)
)
)
(br 126
(br 98
(k 9 19 0x4b9bd30a6d84fcdc9bd30a6d9d615d30a3acdb34c05928cdb01d65b8e65f8d33bcc906a55d0759b63cd0d764c29321421e67797239439417e648b52827589f2a421c5b94b0f31d62fc1d61f4479be5489f04796e25ca194b2ccc92461668b8778f317e43c91877a2e69839625c64b0a6f9aa3942dc758338759232dc2cc258190e24b8b694f45d4100a44b25c3e9926d9620c49bd52ca2b723aaa08b50d55a4664ae81aa518e51b42446a9f5674434ceada33a3ecdc9d5765410f35a45a963008698df1663bc324599d61921b63bc8bb322c81623ada9504654a5ad245c2caba15b0a2a09b91aa2e42c65bd4127e25c759625a50d0b11be3bc3bceb2a5e50eb11e34c6f825ca59be34c7589796d34a0d46e58536d0d06490f2826d872d2f21a75ae20b73cc3526961136d5d0d285d30a324db0b710e6a8b21a615d2dcc79be3ac8b046c872cc979171be3aca91412d20b737243cdb25e2b62dd171d4288698399b65a4b1394790b68b1058b52ec8398da174db06fb525c4f30a916e5dcef03c8bf36ceb012e589b6d49613940971f6de8f20a93b26d9321ca28b4a2823cc369aa0728f22c4b75a441)
(br 109
(k 8 17 0x5b9d615d5043d8b10b704389f2ba5cd6716e54a7e34c2dc978613acbf09186d43c26cef0f32fc0d623ca104d41488112cca9422f84790641a0635cc9b10e48cbf25c2a6878478b78810928792e296cb82f89b17e61d2f2cc0fa1cd0f0919461b46f9520ae10c3f9230a937c21c972fc13d29654cb6a1e10f5043d8d36cc8716d2a6c592f2cd670978be654d987d0eb25e1d43d8398249d64f8a58d321c4c85854b08e34c8f1950ae96321c8115d2a64f473173584a30b7879aa650c9f90e65416f3addb18b2cec39021a727e2f87d23c972cc4fc9781c47302f9024781090e5982993e54817c8f0fa2a49f9de7b9920bf1be2c628d0d2e21e4b30df0ea9914349a8f20a5b3ab887d11e17e86a825881e4971620308da4d4a589b25cbf1ee649aa12e0972c43d887136162a0825c478732c41c87a5f82cc5f8971e42fd41354e5)
(k 9 22 0x2d64d4b88b734c9184683ec994d45896b16e0b71427786d5a40ae4581428b83d64448cb108a3684c8b127a779a6798e30b48812be6fa16012e5f8c88911465a4b92c44d9a62a5173945a82ce5b94b1c64488f1360a90b12842b8832be378458ae93e0f71a64f94215d2e657ceb30a21e57d3f2a4b71170f32be7595b4d4bf058cafa5e5a457c4589f4fcb70835ac9a8d32d4e10f724634c1ac4f8438f32464b97e1a64fc246878b738c7991713512e6f96616e10d25d5f0da0d31c637c57c089164b80d62b92322c2094616445c4b8df2cc4d8f20b4b0a0748686d25c4d87a30a5c44d8c28da329720eca1a4b88696646861448ca2935644a31361044386444687943c7985ad1712e2ce9a9be598718df1a61f648cbf2c443426a1a6a1b223ec6511a5c93217e09f2465f9ee2d64d4e10589ee34c4496e23625c26ab893e7184f8970312e24d4f325e5996a6a89188707587b1a64f9be3cc2be264eb1c21d637d2f12f1be4d80491ac730c6af8919ee264518919f612f27e7593634c4fc3c9c20f725e26ceb23c812dc5a82be5cceb2dc9190b10e2ce21cfb07d96e7b848cf72162dc9e9a65c82dc7db0648c4b90f2161233ac399ee354bf079a7e2dc57c57c1b8990b88e62462f9ee2be58d2f0b70be2849790e5f9d60b717c1425b9d6204ad9be26ca90758f72fc21c9b057c27c4d8ae3dcb98e6758831e65b8172799e527a20c4792e26c7b8318df27cd33bc0f192e24873020c8f17e2e4f313e043b5ea59e32f658d2f3dc4bca99352dc2649781e4409324389f16e9f9d62966a90f2ccc9)
)
)
(br 174
(k 9 21 0x59c7f819d6acdf59cf3087b12a79592d64e41831b6de86d89569416766cdf34a4e477b525c50f19905bb3a6f4ac8db0db19e385a55e4fb0d4b4a19336caca36a58c398b1e546c9c821612e7fbb21b4df1a73ac34cf30ef4e5a90f34c4b8a821132965ac3cc708df27eacb3a5e5695144fc7f8db1ee19d18227a679172f2615690c5564c08674c5172305a914b384314cb8d31c2cc83fc6d86d9829e94f2a6c49be14b102d2aea366316608c50df2963fc9f8c505d3459d1c25e4ba9712b2282c2981045d694f4c095329ec48709a775434aa58a593f48c37c758d31c2a0b5279a1a0eb784698cf16e30452cd114b5a4664879e93aa794d48cc88d09190f59c124149b69f8678f304c90e5e4db15f1e646867a46a5843d674e4246a78ff5646b4ce9a91e4144dea11065c8776456dbd17337a9a8b76a405b9d6eca7e59c9ab32352a78ccab264bc20c96f4146bb90f29e57cde92352cacad262a4a18a5047d8bf03eca094b11a7f98a34c2b2628a933d1b11b36c2c436c5fa7e4d43ec2fccf1b61fe33c598db52c549310b14f51b6746945653f13f1693529e846da937a6945ca8221e6dbb2b588699d282f680cf1be588b94f4a994f14f32ea5ad218a27e52c56cb7a1e5ec65c9fad25891ac48289415d40b38bf4fde11a6162384c523427e3fca32b23c8759dd1676a5414e4e5)
(br 158
(k 9 21 0x1088bf5a443cce99523426a5889a9663bc25c5187797e344df06d975664b090f2a4344bd8f359cc906886d5a4508db1926082dc5892a22c5982c65b8b33fc3591702fcfb4fc26a8b8ff52cf30718bf26a798b71f67b9a213f1f65b85a4989fe52c7b8ef9771828791b38cc907da7e52c1352be4fcd125c304798ff59c4fcb722e718f733c50c304f319e0c9304599313dc4c55f0c919e42c48a1e6982867f843a5e27c4bcf73241ee649e60973dcb911b1752be25e57c9f8d62b2146a195f3ec950a32a4b702b8f712e43c9891b3245c9c62fc0a962c7d9a24d45b99e0f70e32dc678f32be649a61663241c62c4c92dcc13acb5037c7196e528529721592c656caf93f1726f85b95f1c6b494b17e34c758b48bf3cc8d12f0df33c2965f8d33cc1f6b487d9462be54d0f1a65b8798eb2c45106655f1a65acdf1e63126d816e719171ee1be7599e0a552cf306a4c494a509b6d2850c67a2e17e43ce31661c67d8eb0b714316e8b92f3cd693050d0564af9c6588a315221e3e223c4bd0d05b95f4bd690b76444bc8da825f820c8997e38cb102c4a98590de5b90b0e22250f29617e2c54109aa1e3c9662361bc12f6c4b0a1e3c82d69795b2fc37a825499e2e47d8449692d64d42be5c8bf1525b90b14111b27256cb133cd30a317e0d3286b496e16e2fc1f65b85b97e3ac4a8a27f87d86949f96e288d342c2c458cbf05196e0eb294bf06f92f43cb32962899e6884486f8eb2c43a85842e9852fc59846cd325e1beaf9432c42fca55042c4a085222e2fcb936ce5)
(br 182
(k 9 18 0x11a2c4d133a0751fe54b720d143ca0b5219d2727db325c458c4890f28a10f2dece989272f0828ace93978479043dbd5143bd390b190f175896e44e4c48784449f54e4de9a25a8ad8eb08b8da5a9c2644674c94d47546f90f2de5ec50cada726441a2264698c1171322718db08d3222fc4f8b73843049a9be878794d1025cf096e1648d16a1b49ab320dadc86fb2236cfb282a29aa0ef33c588df1c23326889c9820b256459c6d86d664188698df2c69a8a928436c79056d35286b1887a72dc8b785e4d49994fc9ab7a5ecc90919914fc3cc564c892f33c25cb9959324eb0f334c0fb2debb89c93f59ccf1e60bf21ceb10f34c27c5496e7089f9810a321ec18bf2b271834d432b253cf72d5250928f778454d910a19aaa082d66aa82262a1816e3fdb76443046a8df1e65f8cb8b712243d2f06a8ff43ca09ee9fb4a2a665ca78a094369425eea9ad45c56cce8912461c638462a1e9fb260b89aaa093507d9231feea85ba1e2fe584eb4fd87025e2c53f1667d92328c1be2fd3f3264d4eb6640eb172304fb4fc91838c70a7e54d0f60450c0df784dcbaa60417e50cb76947ba7ebd8a19893526b4c88918e10c38d1584644988e167450c6d982758f086aa86bd8314508a91c2a0a1ed2857c7f9231b6a198926a4bd995bd0d)
(br 62
(k 6 14 0x7196e3dc4487111721e37c4b879264d502dc9a9461b4d52e4548b11420e343c264528878f729e6782e9b65086a8eb19eb498221e27e53ca0875962679c2286564694b70a52d26089a9992c4d1)
(br 222
(k 8 15 0x6660125cac84b8d35a4355008b17844bcf09de12e529a22042b2a28b30ff08b8ff52cb7852cbf99e879be3ac28637c79a967798a21e514ac94a325351520bf16648ccf2163846a88b85dc9791752c9f97e2cc50c5a5592dc8304894b2b25285f8d11c637c37ca31a65885bc41a965485a5590d11a6a196e0859069f94311e2a47f15c0ff2b24d4bf1a62cc6aa96fc8598bf12317e2cc979351352469c99e45c85842cfb21e5b85654b2867098a0b10df2942c5350a535428c759521fe26c9a98a2cd4b62ce5)
(br 214
(k 9 22 0xe10778f71e63ec6996e2d2664ff2b2286c89a21144081d6d88513320b337c7b8b7644dca8a4c53527232a6e50ea4a1e14e448cc88d32b22723146fa96ec8af85652350c6454b5a45a4879aa4c4e503f8a30d118421c5b8df18a3dc5c9420f5d901be9f96e469a530430e54ca796e675690d1082264af87d8afa7e54ca58d3048c8d344608d550d6926a3626041be43c519aa2659106aa962469faf2d28352b19814d43ec91a861431fe3cceb0f31aa3fc97b0e1b63cd8152c30e518912be1aa87a7e2861df25edb987644cead2f092e2de61c1e8a58cf64c52d230508df2dc7ba7e142d287919d5a421e6289517219e394eb1430ff1e63543cc6a982a58b797f30e65cdc95f4fc8d037d0f1223acc5284296d88a186da964fd6114b27ebcb4a1b34bca994b1e62ea52d435a4977dc2eadc9911251a23046a86b1e630a43c2c4608f325d170c11aa7ba962b257c35a5e24630a3042e45892ea586d92334ab1a9e1d61b61d65dc6f9a63054b0eb3ec91a860951caec8c10b912321e6a8f325d3f02cd4b45c5f8cf0d321e48c50d3f2dc53c4fca5871166cb859a8616e708a1a2eacad2e582d25dc6097e3266d8674ff182758f70bb9e6584354f734d4b05bcb71667f92f06d95334cf750c0cf1627298a3047987b8f31466a82fc798a31425b9c29fae60b716616953ccf16236cd109794334a509c2408af8758c5091aea69a8658c50d3521e1aa43d3f069ad2a9a6203cc8b96e1854bcb39313fcdf1a619e72865d850d4bb26156f17f352b19b6628728cf2c42c6b989f14272c50cb1385414345a86d)
(br 54
(k 8 18 0xb1152304fb0e348c1a6588bf182a5870ade0bc96214440a96ba85885889b1c26a8708a904268843c4b850c9a966254b1354488d11c214b384c495f26a5f8a20a42fc728d51321e8b96443122f65fc51b0e3acbf06f90f2ce45cdb0eb38467839962628b3172304a1026cc11726a86094a1c6344729fe0c54fc8b95333c14b45cbb97e34ce15a43ba6a86a9620e52c471021cf312e286728a19d6588588e5254c51520a52fc08a5f9620bf59de10798351d65f88314234d7338541)
(br 134
(k 9 20 0xc11be4bc75843cf72ce07f8fb1be51871922b38f71250b73550f4fcb480cf64cfb1e6b4a5ea7838c3c233cfb1fe37d2f0b71a27b8708b713217eafb2248d3f5841c638475a7e48c69ab60d50d548c2fccc8b1384418990ccb3a62a7eac8765ed1317f4c28625d5362354d2ac69a8c486f8f71d61e65a4d32469890f0c5162354b78508f758d3554c0f33046a9ee1be3dc7582e4758c137d3f2c67d84b8b914a3047183045ed2f1ab5bca79be29e304eb2dcbb8ba9a6b482d237ceb2dc6d8d357c3ec758608e538c6a8d322e36d2350c3fc9781ca9197e34d670f31aa7b85f8e31a621e1a62fcdf59c3cc7086f8a91ca5f84f9a614a15c284699be6da2e1a61a26d8798d12e4588d53ddcb066428c2e8b16e4d298a294284588a5304689b61722fc36cc13fc234528529721a628cb10589a63fcc13cc14f45c9f92f17e38ca3087162248f70b332e4d50f3549707988b9463fc608799aa17b1467d9ca5f8f705dc4b8f73ccbf3ac21e3fca317e30443ccb9d63dcdb16f26a384354f734d730284df24a708ff1ca2e43fca91661ca58902a5833db104c4e59e612e59c989fe25e59c7f99e6f852cf334c694ec91719e2a4e50ea94212e5cc758759ed5bc992c66d98a19e52845cc50e54bc4fcf32c40fb37c5b8976c4b8837db16a46a4ecb4a0db1fe6f92f394b90b30c522e2fc34d6306fbaaa18b3af63dc5ec7ba7e2dca30699662fc264388b13150f0a30790372e4df0919171a65c9cab49aa0a533ab385296e22e5ac59c36d172fc2fc51962e58a58a31b6146c78d30e258d7338541)
(k 8 20 0x694b4833cb0a1e62897abe37c7d92307da5e37d0b11735217314645cbf0e131417e5199e2cd2f1e158421e5a4bf16634c67a36a593126a07116e2cca31e13ea5883142463fde12c42ea96565d90f096234aac94a9c83acb71be2cc69a867288782cc4d82c98b28c5b935286689ca6a8c10c50d52b21a53142c4e132e3bd0f087ab23fd4b0f28cc900b4a5b9aa564fb143644699a20ac9913ec879a2528450878df1a63ddd910f2e6144b70175e1764c526232220cc594a2c5351022a5450b48e116e304344b898aa18cc92f0df59d5b2b20e119215cc58c16642c85641a9a262881152a59350c54e525)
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
(br 110
(br 82
(k 6 15 0x4d86fa164c84bc9c9326d98531c6484598530c25e46c4498e3ac4593916433c6386384ba3650c990c71325b84c8b74e4b506393218a9c87a3341c4668638b318a335390c431c4c98519a4086349919a2dd0d)
(k 9 21 0x3dc2ba4098e0e22645190f36c7f85cc8db221021a64c812ecc902644fd015cac8670fe638310c6aea721e834d5d04f55d21ad49693227e8f25b863821ab991b64431c3d2dc4b8990638973f46d32450c978ea8da28c31c2dca3014d992042040499125c3387a2de37c4095d06f843755911b427a54ce8995574793f41a52ba7e8df0da6153d17321e28d4b286c4837c2ba6d8c93f4c29ad2b24b831146389860f714636c7e88b87b9af36c0957474cae861b12564d68da6086954328234c9787590f0f24c9890793f466836c6f9890f22b29caba13f57438467a726246d0db132324369fa10e30ccd28c6941177c5395748681e92f146675ad06217431c1cc493f44e421a639812646a49c8ba3c96e0310e21d4db07f3ac7f8398da334c100eb13e37c9790b614fd21c458ba5498a0cf3149e9ad31a0fd3241fa314970c118a31c7f0c16b475132368468c70da1e42889901990b304628b70b718a7085645b8df4f4b598601231c36bb20c3132eca623aaba2ba2dc07107309730c3d6653d0ba7e86653d624564d68da0b7186d48f2408a90d4128ea8e10d69b65647b86d3043c8c48a91323349c8669826288a0c319e16e60822d591826291a1590f2628fd3843145d0c30ff3043c88a1860962cc990ac932228c51823686d862cecb325b8c1067b32468664db19d33cc50db11418e3f45d08ac88e12a405bab26fb3a025e6786aac85d6759902e8792dc708c33f40ae0df3162eb3acc95240a8a16e30c0f2709fa1fe1fa614c304303c9fa4e5853840c725cb719e2e85f4ac87e9136443f48db0a618879d64c8b213918e7084b98616b3ec9185f12330c9905d3044503d859ccf1ee519c218922e6193236831cb706f16e8d827d850da2645b98212f33c1fe1bc63a367081ac8d98e5ba72d68368793b210e28ca292f0870f25b89f1747e8452a4b5)
)
(br 126
(br 90
(k 6 12 0x38413f2dcbe98f3127085d13c1e827cd3186664668b718b2be12f30c6f15f18e4fcb7384590638c32d60c73acb73843345d2a40c318e599c243d35)
(br 102
(k 8 19 0x15d33234cef0a90f66f992112332054c91661ec609b630c3026d848c648db272ceaba5882ba4fcb11862e6599b6324e105983240a9b63dc778df0df04a3dcb343c50cc305195343c7ba46cc8778f75a4810ba8db27c03f9b65dc9f17e7b89b0db21cc9037ca58d31c64bc77ab622e3bd690e348cc31724081366497e08ba1aad92f21e619c232837c7b96631c25c36c978e118e598b932430c2d0ec86207859d0fa6db52754fa969246324be9810599be19c618a313625c45b323696209e87bb3af09412fa10f1ee31cdb21630dd904b87f18e6d90b1c244b5218f37c11e4b856ca193d2cd1710f21c639b642c18e298df1de648e10c7286384978ef1be61b3204196d36c7086f986d488b8f75a45ca1a4084b9822a8ae8a924609704e4387b1826d8b486d9231b45a4ca8f209736d0d2c4c5)
(br 98
(k 9 17 0x5497e2dc9f8a310d07a10e0c4a9182075b4a754dc90d52c5e5455d4694053845793a2548b721a3c83ad4b13948cc285e4a96f448d991953321e4de90885313e548c178425e5146095218286b723b2a08ba24a434d48868919521243d8c11742d0cc84925c5185d0f21d6174c12642dc3d86d0c328a4bc50ca095b15b1cc2a8e263c9709792e7581c46d12e23c7598e58846c18647a1e3bc9708785525c871751fc28252c619de4fceb146649b613f1d6174db06a4ca8ba24871122ec8a597d614324a287134a33aa5ad216e2445109106054b614a08278b73acdb13f16e43cc70c322d0d0648db21a19c4586d98e758622c63acdc9d115b2d26189f09703c9431864b9b63cc63cb5a2e58812e4d96210825cb11441d64fcc290d13e3bc8592e648da06d52c6190b2823cc36ca08f318e7593f13e0421c4c912f18e0ad90e12c1b87936c36c9f25c5d2a4df0c70c314b2b66d8614ba9b67792e0ea1444c9820438b136cef3ac0bf36c5889f1868b85197543c75a4605c92e7790f324d3)
(br 92
(k 6 11 0xa593d0b21be8686a55d2042be2ccdf1de9a8325351823e8638d31745749a87d5142a44c837d6722e204439863246509a9923046d)
(br 96
(k 7 15 0x2ba784d2818ecc95d1de6d8434aeaea2a8b73247185128a21e2e85a53d13f24a4f41de3dc311924fcba93d6a4ea9a55740fe638b705754b28aba96d0d2a961ee4fcb995f21ecc9f51a56253d0be87109617c971b92245d36c0cc216d28b74f4619c6548ea01217427c2dc459e643ccc8ef34c1ee3bc5f9e62643bcc338c8d)
(k 9 19 0x1461be27c8121621c45cc30af8de5acbf0bf07b9d61c2599a616e43c3cc7090f1549a8619be519923225dc758bb9671b663c19c575450feb7815c3996945c56d671026f9660eb3022dcb39be2825a451a2e34c8798625e5149e8eb2ce4fc618b331c1be1ec51ab62cc5b86f8db051981664590730b359c814bc07328cf718e2dc7f0759be4bc778758c712e13c9796e1d61ec318fe1e824aa18f2a965041662dc519951646f86f8221be9ab22ec8aa648ea24a30c408c8835324719350be8db3ac8786448931c32a37c4b8eb28c298a5943282435750dc89f9536f59915b1be0d4708eb6053d1951d612e1fcca96e1b62dc311bec89923a9521523bc6987598712f0eb2b61de3892e2dc25e4b93627a4bca0902548ea2e83acdf21e17d57cc596b2fc28c2b8bf06f8db3dca93244b8ca0b395b36c409be19c1b65f4a08d313e8b90f30c322878b331c1d63cc6998e35e4b90f0eb12e18e27a7596937c52c6f8d31c2878ef30c0f8b329e9023bc4b8df2a4c91b41bc34d0d0d306f9a64948126a43477992352744638438c707a1e50d0de9a630cada6a18e1be36c4f10f18e081664eaa5e34c730b693d25c282d4aba3229a86d8f727e1450d0f42ba04fcb714636cbab524092f795d9154c91d40df11e1027b8b71a63989b1d4248ba09f14626c8910630c37cc704f4810f328cc71be25cc91b4b10548b71469f95329e4d421e4fc978e22647584bceb1e64349a98e27e0fb5a4df0753acb704fc6f8eb1b49f16621c419620a656c1d46e47116e21e6fbea13d2a6cc94b30250452c6fa6ade84f8df1b4a93247d)
)
)
)
)
)
(br 102
(k 9 19 0xac8810c3962cc8c70f725414121e8ba363fc7b8648953cc36cd481d1f5574648a937d751590d336c7f8f31732be5f46a55d3840cf28c479c63848108d88597b18e6f8db1eecc8f31c252a721521ee2a44f92a1c61b4a5304143174a79ee3245742ba9fa4646ca58d316d28634c6094b3dcdb10f1a65cc0b1174a32f6324878588c134c61b2e0b49e628cbf1a6c38c697b14642c878c35dc3244fd0f31c7b9de162314368ef2f63dc6cc598d306ccdb19e3fd991795755b18214a004b68a94f49780a920c9e8a32724bb2e5ec77a9653d0f0c697b4fc34c64ab6af82163695d3156937c2ba798a30ca8cf2e60db56ca3664d68adaba3061462f26496b5753f0cf0f631a52aa62fea78c325e8786791b1e61be2ee3bd0f16a438bb8a519c7ba9621e69836d3f2ee224ea8c0abaaf9c2928a18c7063ade52c087324589253dc5f860a2e699e618d2045b4548ba2f60fe26c698c95a415f36c61a96878879fe3dd2504f8c30c55a459a962965a47f8c9186a193d5d40cf30ca506291736c458a9174c137c30c4a8a18518798df26264865084228b15d45285d04b8c619450ca50ba2a469982718a594318a29634c5dca793f43c43ca795f3fd253850d)
(br 90
(k 8 19 0x679a618918657c31c3d8831161d44c8c31ee369c61a633c5b9d60ba4aa7a1435ec4e57d35e15333c6054b2be2ce33c7f8529170cf1467f8be8a56054b0cf0aa5cd5f4e4494c7067a7269861581067afa3fc638798ff1a6c28594e47116f30c614b4b129e8d48a318e09f1ec518c70cf146548954947d3841171ee718d31b4174952e414a30ce31ee2546b4ac9c2a28a79390878c74e4a18f35b416628c5b99e3e833d4b2b23fd3d1869a89a94b22e1250da679d610f2ce31caf97d4948b945384c5)
(br 98
(br 134
(k 8 19 0x11719e2ba03d0aa6188b9e64c8c112e174528529410cf14a3042aa1e0b75d425c49182b493e18612e6491714a1e46d0a58cf262ba87913119e43cbd8ba304a90608ac8a317e9f9353ec8798e6f85754118552c624978c116e48cfb0a097526a54ca58c494f56c368a08c90ba678a537c33c7d9a614a174c143c52cf313114a304910c11a648c5bcd2a9e574c736c352bf89f959296ce89f9532966086085d0a09be4ca862b26e4b487507a3025b4be99d1b4aea4a05bc9737c7f9872ee19d4b26234c67aea758574712b24d4a18368296cc9ad875d50f2a7e6755d49410f1fe3eca34fca18df624e1)
(k 9 23 0x2ce57cbb92f152a594f025cff46c237008e24e420c759411626e459da95d446d5902113104237258aea3520852f0db305ad152a298507d9390608a336c458638cf27c548b90ceaf2438ba10f122504db18e5b8511860da17433d392c45642a9326f846c438ba17f2d62dcdb19e609393bc0ba2484fcceb52564990b730443cbba7215346c77986758564b49be31c75878579282565393840db19e57cbeb2e4b9870759923ccaf8649c2bb819e604c331671cdf59c21e3ac519732c66d83ed675ac3ad2317f10f16ec49ad33a48dcd0289bd28cc91835a53f0f3186ac8918c92d21d6146c0867b3221ec48bb989332325690ef1b6d5a96a79530c706fa7eb39590b1975316c4b9a5f5394955d04e5b933a7c43bc7599d182cc9526b41c29c94509793f494ceb5a24a548c91b4c2ada04884937c7082444590e2dceb14b34c2dcc15743ac9c8d30c12720c327c564b493f182459be0ba698bb8b73ac1deb589f2364e4e15744aa8a4681c29c8f31a724a2a459cc29232b651b862ea614ce9255ed4b29e0d333a295a91f65e49886f8fb4e54512504899e19e56d393bc192be8d394f52caf83128b94f24aa5ab62ea989be1925ec698c714b29e5fcb797333c6244e51748c989e612552c52c39a878ef49457cbe8a34e4cf15f31ce1574181312b799d15f24643d391b406f9131747099e56d390fb50c4ca8ab68a2852cef34c2be2b21241e85703d45ccf22c77845891294df23535)
)
(k 9 18 0x28637ac288d0ec95930abe81c4c71ee3ad3d1b4ea8cc92a1220c2b7a9e97e2dc45854c9aa1e639c218e754b100c76644f9be3cc608eb5d53d11a154c90dc9b628606324652c3fa862dcdb264296099154a99c6a182786392e28cb710f4d416e304f724a43cd332415d1822e925324a90e30a326a27cdf1520cf0f66fa4a07bad2188a58150f719e1665b8aa114d68b494b17b2d257ca59c643c7592ad289e84f5e51541867189f9e63249792a1be92baa27a19d34cbd8a5b4a6244c9e64941243f9250aa244df0c33ad5d3048d0b49be1bed2825c3f8aa25e286ea8da4c85d01d43f98e6fa4a16e50c3dc5b8e613d50c97058d3d43c2e8fb06493e26cf717e6f86f9d60df2a6694af8a984bdd557cc0ac6988d29634f42c67d8eb246a19b62d2604dc86186d8c91c61be4ba861be97b4a3c26e46d52cc12941b4519620c712e28c990d4a7a14b17e6f80c2a19533ec9194b36ca5058ca5a8634c5b845122174db254c12e40c909e638912945183da618b31544fcceaba29e56c2fc6395f4fc7554b0c6a7e6755d25437c43cc70bf244a54943ac338bf0e2108ce9d505198634c648aa194493850d)
)
)
)
)
)
)
(br 31
(br 66
(br 110
(br 117
(k 9 20 0x37ec197702ccc52be9792343c2c24f50f36c870d4992314bb8a50a58c54bc2cc5f8c52be14f3151b36d0f30e4b8548830f20a90e6408a528468899021cbb13e3ec3e8b798f2964fc7f52f07f27cb33f41f6979b950c50c5da46648d30d32da324c117e7b808113e7e93914a5d8991a27b94e0d115227c258a34bc4b9be14527ab78c58b3246a198f2c21f40751822645f5bc4f98f36c04da865857f35e4c8ac98a14230a69cc38570ea628199826da7e14630e48cdb07d14136cf753c2c617c439b6af82f97e17f4fca994f16f2be54ca793f46c0ec438574e50f08793f17e15c22660c9b142af9020fa5489f37cb705f8b3314af80fe9796628c6f92e5dc50c718c117e7b8a09450ae4e446850c50c459361f58b18717e1f55f3246cce287f2be5085498b2b257cc10208510b2598d99ca6296e17e12f27250cb317e4b88d94e286344f709b304db09b12e29caf8af97e272514b7294ff0d98e34fc43c9f97707b9b622c5496e21e62a722ee4fc6bcaf8ff1ee5ba860bb16e54c698bf3dcfd0c918a44c2dcbf46c1b313e21cf72ec5f8c54bce1)
(br 126
(br 111
(k 7 14 0x813345f8b193f4f41cc71ace5b81362ac311525b83061f4a92dc979ee25e57c870ab2163689707b9060f720ca314b50c4b93e16e1522ac870be33427e334b726c8132430a1ac310c2992ae85ba1a15f2ac8689f18a29c6d1666a858cb5831659a822ed672be54c39454a7a5b8528bb35517)
(k 9 23 0xb3861c87902184a12cc19a09f3dc2e8bec58732c621cbb0f713225c2044b976166668ab34c1c64b8bb3543062cead8166b390e27d4535a6d8d33140ab3dc439760f710e5d9b60833dcd3384028cc1ace6ccb1a8a43843a966d852c91a1e0599b65b4bb27c55810e294db13e598419460a35fcab1fc1566d9431bcf7017cb31061d5514ad94b43cdb2364b99202cc5f10e294bb19a6d8d529c30a879632de1911526d8d315d0b25c4f75143dc5cc163362d798b54ca2a1e3ecdb4f41663ed6f03f9f6b1a820a0aba5bc4199263d672dc1712de56c3096936c69a8a15d14a56cdb2ee9e811b76d671366da9606a56b574b1a822eea294b3dcbf06286a9462a45d9b60fa21cb71692fc718d30ca99b3526255d2d20db6c5452b69ea1609f16e334718d34f42ed4b57c13e628629913166bc4d96e2fc5ace304f8872ec5fa9634c1425d8d319a78c58ca29fd2c25b9533dd4f0db16619d1020a12da409661ee559b61c242ce333426c10e124409ee1364b9660f736c4b93e12309736cb58992cc418a32ac8582f87d16620cb7324020c7f2a4f7324fb05ac3590e26c2cc9707293610b0fe624e5264518cd073284b714e6d98a9f82c68d9b631e7089f85dac68580259532cc62b1626cdb25c27c6710e878d9826d7325cd18a72c65f854829e4b9630d629cdb2841526d9061e31065d8b194b2acc91aa1422ac5399a04908178c4f8731452965599208117c39878c9f10e64976599ee9782dc5099a1c25f85bdaf264a58d518a02956329c438732ec2645d9a614e081284b33345fc14139499142538a917662858ce114f2c652c8688692e46ca509714a2a4990991366297e31e2ce5988dac62c626c3984093d6547086610d294d52dcdb16910f2d256d452de50443d4f14f176b19430b731e2fc2dd3d34d0b0694b190629c439760872dc4c9a616e6686997e14220c528a9040875284549b6264b33dd17)
)
(br 135
(k 9 20 0xdb4bcb197f2c21b638c5b821c7f84b99ebb842c67b2657d670b99a3246438ff2eec383fca90d1ada978e11aa7b8678f71fe5bac258d3f0cf16e1b660c3026dace8d96b18715234cc08b38cbade57d892fe9eaba2c661cc095d1693128d8c10cf0ff59c3fc8730e9f89eac2ad87da0b0d29829f9692c6574518de9672b62da2dd7f3546f86e41a2b6b4a5a53f2de58c70a5eac822e3fdad2ce8d85f8c55fcb584f84f8f73548d86bce51763dcb74fd4f00bb36d892be978c116e2ce8d86f91b58c8595d4f55304d8d31c24a816d61c5d195764ceb22548ce9a92ceae8c18db166644b38c15c405bd6d37c8712e2ccc90a92fc5285295933c2a4db08121626c1024b86736c6f8a53fc7b82da68976322548c53852f054971176628979c2152b68c116e017c8d3444c8c533cd55fc34a5a60d0bb18b2dc698c134444cb38e11a62ce6f8b79675655d05cc34c8d7a45ccdab4ad89525b56b5142048d8679170a917e978c289b30445cdf16725e304ff1aac4846c7d8e32a445cb39763dc59ca30529766a9c20e33043ec708d525e37cbb57d4b1772ce61cce87d8ce952574c2b12302af84d8a112a3144b8c10c11a2314751523526044694a18a2dc2362ddc734c5f90ef38f38ff19e22844cb70bb1b65f86794633a6bca9095152284d30b6b1621c898bf3dc2a6628c116e32e34c4b936316b586299e7d8ff63c0af91a5d8d3344354c59462245744a94212a4c8a516b19e6bc3dcb72a41366d8ff095354c102946091ac597e2ba2a4c56941cc2c2124f736c0fa334f733c34ce304d91a1b638ca53fc264678e335433cc52cd39)
(br 162
(br 182
(k 7 17 0xc3b4a5050887d8a789b0cf17470a3650c64ca191b675910978f727abb807f8db4bcb3b270091310415227cdf22633a59cf717458cad9674f5870fb286c882dcfb0c13fc3529796b1167b8c5226b9b32100952174f2b321e4e290206f99b1a6f19f644c8049e91361c1fe50cdf0ff5cc89b2268836cd49323146489f9533ca2e6c59437145fc4d99b30571)
(k 9 20 0x4a8d10ce3546788105d8df1cd0b0c916e1562b83d0faa187f8df19e62853c8134c10b37c7b8c106f96e354a36941ee5d8409be28d430a334c5f0813225282d63dc3dcd32543c991674e1064aba33a4f49c9525c4284608a90a3152528548c11046e44b0bbab2644e111726de30b386756945cb70c942c504a91670df45c38ca79c28d97f0f750c14337c7bb320f7384a19a2978ae8a19a2164d517f05496e2ad6b0ceb32dc8699366086945ac55b326e4f70e14bc34da94e58b08714e2ac718674cba36304102559953dc65cce8cead2504204a0a366f8b59c65b828cb996e2ac4bc518df3246aa8617615215c6a90e85846c719523441aa4bcf721646cbb12f19e3dca199270b6e17e35432442c7b8c11a6ae86749eb62549175ac2a47b8a333c1147d9364c87d8ff0ff01d5643caba5c4c52340815dc9529e5bcbf9312b21fe3dcb7833d3f14325e7f8db9eecc8a18f71aa4bc254d112f1b61fe33c5ba7e34c4bcf76659d19d3aa988674f74e41c23ed1b1ee3549caba0f725e59db538a7841eece9b5765595cc3dc3fc69aee5bc22e3dc6fa86c18c98698815dc67500b061e9675b1694173665433c2aca960d32165fd9d09f8f72b6ce84bd9d5cc19e3dd970fb34d77665411172b665cfc85b91b22e3fcfcaee1feb98608df6dc09f96e3457f6749e9b6b486f9c52621b6b4860d4352cb9ae21b63fc2642a4db26c5fc9799e0a97a43dc7f8db1be688418b70db3449b08d97f3846999eceb23068344db08713e6486487d33c37c98ae2644192284609fe1fe6f86f97e33cc50df36621c33d1b34c1822fcdf0354df2c6cc898ae297a160db1be3dcc90b3354698549731a662a8615633c7b87b97e6bc628d33846d)
)
(br 180
(k 9 18 0xa798736c2d67198742c13f28ce318a3342c664d9736cb794b0708b728c1465b88b2fd1b0e316e4c4a59827f81b60fe6295353c146628bb4fd1b33c2869e9832b252c314c48c10cd2b244c1a2b5b8e2b2628ac8d5312c596ea786248d8c491b315974fc226c490b06a96e3fd1b57c3fc13c6c47f8cd18a304c485b9aacb90b57c3042f8da4382ac668c53fc46ccf15f2c6624ce99342ca70afa7a54ca785bd3d2b26743346d58333a624810e315f42cc18a519d4332604fca79565b86f3367fad6db83445088142c62cc913d1b34fd6b61cdf0cd0df993354528559926f86f8c91a21464fccd312304ff0a510b29ccf0334434df58c6b418a539fe3ed93226a78538fb57c1be3ed5f4f49f86f8db54d8702266490b57c27c7298a6f8b30df2fc87030e5985f3fc971761fe5f8cf6dc3845288591b1aa3eccf10b2fc608ff5dd2f1631fe2d63fc4c49e9412dc1425b8872ec17150cb719e528c497e6f97f014e50ce136cbb1be2cd2f0df0df2ec70837cbb1662fca512a8d838ca51b66a84f4a796e52c6d8ff30517)
(br 54
(k 7 15 0xf73347286294e19e548598c51926f8559320cd192558951321b64fc9f0ff29cc10c51662a44ca7235a4c4ad95327a18a5cd4305494315638c6f992344678648cf1c262a7e09fb0e6f9236046242cd4352c2cc5f8c54e41ee2fc6f8d519248d630a1992334688a74fc2fc7fa721932963548d8df3243848597e34c21c7098ac284b8a711238425e7b8a717ccf754a3)
(k 9 19 0x14b624b98fa92f2e67090b1395b5670a599234c5d9f611b1f63fd3f1734bc9c98a62c1634fca5a5e296b0a1a0791c22cea5ac258cae87f8ab2b69c8a793f46c4e4a5a5e6781ee3247fac6978a785b4db4fd430a19853fc978669851ca9fa3614346cc98f71be0c22a491b12c08a19532b63163fd2f4e5b912f1f614a324df12f27215cff0a11922cc5d8df1329f8858db23648c3145f9fec386f8ff21c2ba2554f0db2e22547fa7e5b9361170a18e342c7fa7e34cb7036c732dcf707b89f8ff4f4b758c1ee22e6796f2be1ee9f8688cd3fcb74e4a587b8538cf2963fc324559ee6685389f99e3fd670629663aa5e22e2c27b9630f74bc3dc648ff1af6254b30450442c979672260ff59c5386b16e7dade1632dc58cff192c382a50d35a50c5bd3d6041f623467992a59be07b9a95ccca94f6941062cc718b99b66487b8e31f65d8c550c3dcc49aa1613dc678ff4bc32ea09a537c1b6a189794312f286eb86f9f634d4106fa8628637d3f27ad287b86d8f709e44d2f1aab992358c282868fb26256c36c5baa64f436c2595b4fd8709f9be4f4ad9530c533648d436042a6674a18b33dc1667b99e2fc1667b8fb4bc504a19fe9c86d9230bf1be334679893fd4b28c334698f707d9763fc728f74bc25e45cbb09733469836c8127e7b9812de19aa589b50c1c26688d4e418150cb1992314df08b98a33c234c926408d20cc91a21ee2dc991b616e62833cff1c63eda514118a694df05dd431431f6858d310d3854134a25e6b450d3d5cc91ac626256cee94127a0ff37c7d8db4fd8714318537d8106a91a384688cd1fe9c86487f8ab50c6998952ca3125b1)
)
)
)
)
)
)
(br 126
(br 100
(k 9 19 0x238ae7d86b4fc3d8a505f35e7584f95f0af9722ad0b1e64b84bace16f1f61c2798cd1aa43828c1b4b33ac668d521610e36cf325c29e25d871160fb6156737cbf02ecd991e2e65f8c28409b55b429460cb795b2cc4f42bac61364fc9aa46c390e0c50fe47b2e6d8504b3246384d305289b21cdf0b784d858a9ecb852ca295d62c17e1b58521c4dbaa2b61a72cc55a7e614b79815b4db25d0f03146b0fe14215c628b32c433aafa7a7590b0fb060d4f2ce57c971a73ac8b0470be334b3897136408759526f90f2dc0db2ac5f9773cc758d32861362ac13d0ea31583176399d65b9de14336c9f8ab16e5dc698654a788736c798e108708311e6d9561b621cef13e2dc23c1bcbb87b2ec4389f1a62e634cf30b99635149f94f2825b9d60db17c3e88719a176699771e637c37cb725c2d62c8798ab2ee9a81677559152d85294185574a594336c5b8cd14334d23284156c293f2e65ac798b72463ac69827e9186f25e759020fb2dc558d33bcb9053ca30e6504eb1565ac4d4a09e61d6504b58f326a9197e2c6306b994126a4f49f8f197b4bc6147581a87d1d61242196b30a08640bc61cc4f4c289f99d5042a440a860eb4f4daa8aca830e52ceb204b5831edaa96c2ac20a11fcc988f2965cc21c972acdb12f0be23c518e397f17e23ca09d6798b59b910266821e34e5ac5f11e5cd6f36cd32ccf7)
(br 98
(k 8 18 0xfb37c45c918ab394758b68eb2460df22ed29b91e45e427e6f90f21a3c8715a40fa4389f0b48b71564d83c90e4b86d0ef1be758759412a45d04da8212e2dc793540b7332728a95040b31d65b90f06f9ca435a950426ca1764c29326d87d8778fb10f1f65b89736c0da6f8fb15634cf30bba82284af8d345cb11690c29232b66d8e543c2b65dd4145c1733acad9b645cef17736656cb48ad9695154f1631e63ac72a725f82165b8a722e10d0da1e50f22e58843917284db16927e6f89f9de66812e1bc599aa6f8ef1d61f67987d8bf04b30a17e3ed4f07b1562449b1d64b8ada2e6d86dad697850ca28b30d50e6272575232b60ce21cb592f1232dd3f504db0ada826f84fd412467982dc6e4b590e244db13f246798cd28567)
(br 106
(k 9 22 0x58c6309f3cc698449c60db2825590f1f69f89f8798db504b318705297e2e459b4a0d343c8d8f35055b08b93f29e5389714128a31ea7b0e25e43c8baa627e504b75a417e2c835ecb91752c2e466a9e17165c8ba86b484fc590822442cc2088917e58a8215628a5b82dc2c9710dac887d8e35a4b912310f2860ce7dad25986686d4db1e659a820b717219d917f41b62dd6329e16691af23e87d9997944fc38c7b95b21c54c6d92325e2b648d171eeb1848c5b94e16e34cad9232e45fa9e1ee2d24fd872e229ead92f19d0d15b10e10e4d5450a526a2dc330f715623c2b89f82cd41574575452ddb367438c5f9231711e40da6f5715056d7b419a338ae93f2c619d0d0ca0a1b6a6759902c97e3ec2fcdf10e3163ecb8ac621e45c798df1f648c528cd2cc6750416638c6f8bf16e448e10ce8330b2394890f2528918b72e5698842941762dc5291213f22eda9e533a19cb10b70cd19c2952f2e5690b70df1ee1a519ce52e4588f216216248cb703392336c708df1a666819d0f22e37c0661f4db0fb2dcb114a06736c558f31a6184cd2cc6745996d23d410642820f4449622fc488668b348c1f4a51692e452c52cc39b31565285d8a188ba9653ca55a445d7716e19d52ca1a460b9166528b74fd0d06da827f42f2645b325e21e4bca0b528683c89116616e5c8fa0873665dd4b286ce9ca06d31636cfb21e1172443c8a796e2e5231669ab720db3ec5f90b2b605b4bf176ada8217ea58d305f9b63cd2345c1f6164b885386b3cca50cd1466da5e0ab2463ecdb4fc9b0db17214a26c5c8f2087097ac630e6c5b52e686861cd997e48d6706db0e58cd89f6a585b90f1f69f858d4b2a65985996f2be56ca7a6a27e4d59964425e43d3f2a61970a52468b90654d4b5a585)
(k 9 24 0x8bad222ead87b9d65085296938c14e59c438eb36c518ad8fb4d43226143c8eb36c38c9f0518df52c9a9410e35dc75a1a52827c2842c8eb434a52346b43acd69b627c912fc22e3dca115631e38c27c868df2941be8b86714e3acdb0fb1ee37cad8eb4d4bf2c42fc434c8ad25dc3dc7d9d64fcb702dc5f942759a60df16e2ac285414343dc44b325c427c6d8971c60db1c2c397622e3bc6f94b29c698718a72ac61c6754127a52cbf04baba57c57cef2a653cb75a4081112c589b0ea19c169204a121d0f0a112e08112e21ca12d26da2e12e54c12ea088136c5596e2fc09e86150429c30a96509b67b90b058aba086b7222eb49b6a588917e7982de5a4879b6509a60db43cb49c6598408d316638c2d6798bb16e77aee0ab1b67b837c6d9422ccf31de2162846f8b687d14a0c2509ee0ab1666d8b71367987b8b738477a821deaf82822944496619414a598ab284db0b18ab36c859c63bd0f4fc284166448811ee0732cc296878bb29e4fc7b9021743dc53956509b61421426d90b17e71a46668204759422ac528114af8c28a31644bc8b8f3225770b98f32968b87994159d5b12f3acbf0c297e17e7593f2dca911715648c10f2ce5cc538e352c43c6f94f4d49c8b9a8201c5852945995b58c20c7185f53c2081e4a51cc759621621849e8ba052a964d49eb2269445ca594f5a4890eb2466d4910eb14b614ce9390eb4f4a09526d82c62dd692b66d8a095b37c2947d9463ace12fc0a729e21d1725c758b334ce505b87f05b9666f8f71de698c8a4629e574a2875883187312c5a9614562cfb0df1ee31e22e588ab1b453c8b1de699e638c5a4af8559a68582ccd30339e62054b0469e62dd23334b9)
)
)
)
(br 134
(br 117
(k 7 13 0x7f8cf2ea53c70862a7e27a36cc10c11c217e25d4b0cf4fc13d3044c4c543c4d4bf1c2c48304db19e3157537c6e460d3f0879b6a5a4a0708db314689fe1c252c7d9bea18b7829e5f8b919ea0870a967f86089717e6f89194b4fcf302fcf31b6a58a30cf43cb09431f61fe0a11b6a594f27e79961304f7)
(br 135
(k 8 18 0xd8a82564a78e10cf1ca9f833da50cf16e3dd3f15f52c15f394b681565f99e7085f9eea09590bb9c22dc4c8c54fc34ab1a6a54d7f3540f70c89c63dd532be565352626aaea0cf1ca9fad613f3845ac7d9590bb2f2b3872a2e4f44b95333c296314bf0bf18a668970bb344599fe028ccf17e70a2e52cc39672a61ca9e9b63dd2f05b9a22fc558d30b4aea4fc1fea79535ac23457d4b584e30d51752c64bca594216e38d6936cc10b196f29e9a87d85189b33cb18339c63dd3f01763445face6d9c21c27d8f752d250d1182334b08614b70db304b3abe05b58f45c354d8b0eb196f2f659caf86a55d2c6b58d8983585412b24d416f30ec48c38b74d48bb5e59c2be6da5e5a5531850d88ba694b19ad304ad95d2d24c54f15f15313658c518bf1668b88b8e165c2a638cc119a2fd6752cdf)
(br 189
(k 8 17 0x38c678f31663f8bf0a59fe2fc68852c519fe6f863d2f2be6a81bea58bf3fc6a9c60b79f66f8a333c89867a4616f36e61cdf1467994e19e0e32ec504cf1c43fc3fc7994e113504cf14125e5f9be5e56707faba1bea19352b24f4af8af87197948d3f2dc37c5b8504af94b31658cdf0571467997e33c71871a468b889852c989e62dca18e30a096e6f82c54b304504cf1c28b9a62860ff2ac698694bf1a6575771661fe3553f30aa586e4679a5354fb0df2ee5cc9f8bb95d0cf58cd5504f7)
(k 9 18 0x44cdf314588d51763dc798708b7182558b194b1c25f85dcc11aa5046d8988b31828b82354b2de4c54f34c34cb193f17691824a9a9823344fcd289f94b2622648d3227d83dc8b9772b62cd4b34c3ec7193f1ca918a188b9a637c31e3852f286b18f729625e3dc79a7ea08fe09296233448a964fc9e81a22e4f31c626a6a8e152c384679f61e64fc718cf48c8d13127a3ec91848c8d0d3354668e152c9fb222864c4bb87b8678e137c4c8d558c48c6a8a91c2a593f5046d0143644cb9be385171fe19e7b86fab6a08c28f72627d92309722e32e25c9ab0a18545c5f9661c234d5b0ce9e63fd2352c48c24656d1725e3fd4b5d42c66f8ad9e63dc1a2385e30e11be35479959314fb0ff52c3fd234fc352f094134a69cc4975574a314129653cb58312ea99336c31460abe29e5b9873ec1b62a6a79f6b7815f50cb73ecc39c22d614e6b4d31f62fc8995929679858cb7977246a183266f96f50c19a4f4df3cd410f31bea59fe0df504ac95327a678384d69e606096e234678d53cc344608cf38d231431bea5833cc530e7d83ec6a8b750c92abe9f814628662cb792e7d9d72be21c1f654c9718257dab37c37c6795f4fc1b63cd431c2a587f81f64bb2644c7987fac6a793d27e54cafb0e29628225cafb0edb82c6709432ec679131e6bba5e17e34c50cb704b972244564d11423042fc728c123412e6d8bf29419a6993e098946698bf354df0a09be678284df3fc14b29e54cc1051bb227ab59722fcd3153624344698b750cf30608cf19a354d3246718574a59892ec61c6f95f2ba564a597e34ce145d69)
)
)
)
(br 158
(k 9 18 0x1be2fd6912e2be2d26550f2341c61a250cdf1462a450ceb21c2eeb494b2be4b9920da0db316b49a22a4649820ef52c699410b71a614b1a6598b730e6f87f8df22e718bb9deb48b98a52822dc37cb98e31de67822936bd81b63bd411a6588c16c45cc4d80f737c3245b9dea095f6a4c0af627e61cc089f9173ccbf8af8588893bc31646b029283248d305691390db1662eac09411a5564b49be3dc77a1eae845c4e50f3625a4e302dc59286648bf3bc810599be304af8e31ee3bc37c7190b1fe0972be34d2525e6da1e10f2dc7b8ff0a594a4bcf32fcd13342f60f44699230260a6a09f1b65a4e316e3bc9881828796938c10e4f82ec5f18243cb73bcc92541b12d228cb396e169505431de668a19391be286b487d8bf2dcd10bf18f29c6f85f8d32dc3e85b8d323ca08b48b70d329ca096615b43c43cd31752c6a088325e9896733c11b1be2dd690da2445197e1fe1c6344979622dd0f05cd6b16e988990548cd262ce99e69a2e10f1a61d4cd1523442442e99e2822e49942c11e1f50f1f650c758588a51722cc978ac8a546c45d4312f32e7dad225e58c6f84bca512e34c758b722ea185face3ed4136ce5)
(br 102
(k 9 21 0x2fcbf8708df1c62c459a1e296bd8b4a1533a2169186f8f72dccf04fcf35a42966f8f35ec9b06999e644bb9230918ef52ca19922862863bd4b1a615d4fca5a4651821ce116642c7183026a55d36657c57d63384598af9c61b6324ef4fc57d2f0e354c3dc718ef53c6f82ce5dccf15d1023453f14a708bb9de3254b43c179384b09231e69f92f1732be5dc518f352c3cc69879a46a183bcb729664af61e60c93cc718ef2f63226e55f4fcac9530b71b616221c719770ef2dcc91a6a1821cdf21e33c53867aeea5ad29281b4b91120925895d0879623448d0aead21364c50f3da3c85a46d8a9a1e1632fe2cebd9ad2bad4a82588918d33441465ec6996126220d412462463a97237a12f6c4989ad10b5e4aead223614cc386d8b14bd0f1e4c50779a646c3fc2c4b08610b32242dcd143d3f00e9a51a2469b912f0df20c68ad20ab07459a1e28d4b07f90b1de34d7b0f29cb3a1fe21e3fcb48ef2dc25eb49b628209f86eb48f243c449aa17e34ce125450412e254b714e3c82dc2e8df5a45a4a08b91aa3c9560952ace11f4e5)
(br 182
(k 8 14 0x6940fb34af096b234589a20bc9411743a8ff19254b722de64cce84e5e1075694d1282d48a18d307d0dcb5a6959d2727db32201694a0ae20db6446486db720c9694c88d59c50c5694de9a95041b67b90f5cd710648b73ed9906f4a3234c8838c6f91a644b71b632226c87992689aa0ba145175671392f66a87d86f8ef65cb186e4f70f73cc33cad95f37cd52341b633c5d11a2de6f86288d1be6a8e11e419e43c6995f37c9c843c7da8a4e4ef1e6384a108796f674e28879aa564c90f72e65bc87b229a81d64e49f9873ec3fc9f8a79b69185cd3f2728795f7843ac2b69a94358c43d396e40a22e8e111a3c8ea85e4cca7ede97b32525)
(br 62
(k 7 13 0x6d8d11923963eceb1a537d9d27230436c719411412466787d93628a1f652c4fd892b2b48b489b324df04c4fb246b48c9304282324b73dcd50f307ba96514878c9354b58a14d430633d692b254c9ca4a0d521e6794b14b1e410f19e6a99d3125ac6fa7e54ca5ad21396a44c569504e5)
(br 70
(k 9 22 0x60d411ee38c2965ec9f9e62f67ba460656d46299d5643149190b1e61692f66f93664825c598ef1a675822ceb21e7080875acdf2363ad411a63ecac9690cf1be174384758b31172866f9fe0b113e438971a633cc92b2d68da0b31a675bd202c56b37c758ef43c694519f634c12e388cf1360eb1fe3cc43c9b6b459324d10b319d1b35e4ac9691671f610f59da92b25a56b37c17e7d9de1465cce1079167384384eb1a67986f9310b24c85f826cbf12e7d9821de9caba1c619c5d8e109f3327b8174c50c89be3dd590b30f3314c91b443c804c79592d2388c90b21b43247d8b72b2629a20b39bece8ce8f756442c4d992ae8518bb1363847b82c851345e535454a8a0c93dc6f8f30fb08b83a798c39911e65cd7f10f5643727b89b1bea1b3a3122fe4e5b51363246506f8fb514af877a865642be6f8799393ac3ec5f9deae98a9a8878598c90b22ec16448a6a0e94a1a90b49792b2628991528dbb26241de45cc54e4082879412625a4d502fc1d0e2528a916216e2fc5887134417e38c688d552c2dc4794b43c345231041662dc910bf1662dcd10e20cf1a2208712c42fc6995241837cbf16634c29c558d31aa1be4e4bf0746d03ec698492c44890f0ff10613925e678df2c46a882a58b4891565f90d1152294558d50d32ce014b70d39f51d6a59312fd5f050dd90da6a8b126448cb48d30ff21e5645b9234fc9a8778eb0eb1a667a7262b3a7285e46f98b166304649f952c8d93f2f615f4bc1be68a965642ed43182b48564d11829c81e63856725e5c4b4a862d243d5b26a3069c95931429e664acbc260cb4aba0b993f6c54309f9a9332f09592a6ae9b96b525)
(k 8 18 0x2d2664d485a59d46c1fe1b6b48a12b27646487f8db19d5e5ed46c44c0fb674df1de385992b26a56b1b41922fc6999e396758324b3843b3a366d49f62b63ace11b4f30fb0ef05d0a27d86f86d2fd6934a60828236a1e3bcd2a7235236a1ee43da92be6d92333217f2969f8bf21e21e175770c495f15f6fc52d9337c25d0f06f9a626c85a2e6d845c9f9e69186146298937cb75a42d26a4c50b23c865cd30952dc3cca294f42c13138d0f16e0b9174df1ee17e3dcf36141b62dc4f8d137c9b324d29aa21e37c1f657cdf27229e798e10df29e25c6a992629f534a9a843c4fcdf1c2b38b3b02664794ccb5a29eac8878eb3325c4c906f8f3784bd8511e43241466d8df1b5694941b642c6f82dd0f355a91850bcb0a8d96b1be1f6c4846d4b35a4c59d06751b6b4c55a4e5)
)
)
)
)
)
)
)
)
(br 110
(br 82
(k 8 17 0x4f413245c6f93d099645430c318e3255f1140c31b65b8339320ff63433abe6388b0f72ec9530a18e17425e37c67b1a4ca1a05d0b4504b493f1160db3dc8797652c6185044398e29c598b98df324c486398630a1a25c3dc6387b91618e19c22d851845902ecdb4f4813f4236a192f21a754c2850c8d9b630c6786398a4c8678ba09e98ed29d509196ec28df1d69c9bd28a2be14f296869b621a5b8df02d30c409fa3c89c8c69fa03098eb589704196e6780f26d8c5186324fd37ac28b20c919e3147b932174c288a13d264c280bb2c6cca7a1e4db1c27e90207f19230c10e358438812ac6196e614c71764a87a0df1020639630f42890237c2e9facc80c25cc4b8628f2164409b6384718df1867ea1a254cd)
(br 162
(k 9 21 0x31ace83c84a8cf17539063d432363f45d1c2c882dc638db2040573247f8b719e0a7204db174a913210613236c698b721c20c730f4608610638c937c4c8458713042648706119230c5d8a905d0fe4c88b8f710e6091a22825c548638558a70dc698c10d45f0611ee204731433fa7140df3246186185d4e5bd1821a642ca19a9714354f450c6086e4b59863042d6698c10d59d27207758b37d9d7c470ab20c31c2679431fac88da035304324fd0634b68fd794a906f9523044517437c37cc716eac84bca18b76747eb223e830c4c8e14e43854b05d1c2234a90bb19d1c42e9c518b1b6324c106da721171ee69a964c88a128858e10ee8c18ff1b68d92f0f628d9d06da5e3fcc6a7235e609e5322dc83040ff65cd7b3ad28e621e3fc979522162dc619764e56b08d8a31a607a5db3a264812540831cc4682c90e26c5d0638b722e37d431824e55902ce7d8db31e3851b27250c5ac5ba7ece92a62b3208b6e5068cf11a09910e26ca1b32714d499104f42e8c1132cca727648d1142c864464b720be3840ba1146d9e15b4c8b7238a0a92342e8e14e4cf6646d0758a913621c5d11a1643c98a0236c9b9ad49a50ce608990b98c51a6d49994e4957543ec2dcf718a14b1b66a460d3f0b739eb39176744c8c146c32411430454bca4f42de22cb3b3aacad62b23044c98a6f83147b93d5ac254b71b618aac85f4ccab270a721c2304618708c32343e8c53f55d)
(br 74
(k 8 16 0x18d1896bc62a7e54c22eac9813126a53d0648549b62dc628e143c53838d3f18654cc70e10ba3151706d31a2dc16e638a32ac36c618c7282629fe8d85653f2960bb18651b121fe324468c51742ec7102a44388d18a9f94b1867f8f73044ca5e13f33a6398d1171ee3126388101a16634c4907f85d87910e408e131c36c3e8fec6863424b12ea96e1ec9787b8bba7e52c31aca84092f2ac62b120c742cb186d1922e94601e90246cb1b4a6041c66392f1ee30d8d1177549950c4fc978c31fe089a2e5b8558a33fc0fb3523a8516942ee624c0b9a4f46d19adc827e384919176a41c29fb326255d1532c648caebaac286953d302b598e0c73847f8b30c08b31b4668ad93f2be315a56e439a368438b3575850e1352b5a1e1d56ecac843d530ce3fda93ca5ac3847f93f6143fc3dc4bc7fabe28db91e55ac3dcc1b0aa083fc8d08a1760163539)
(k 9 23 0xac81c4898fd25c3f4a71b4f28548590ab054a7e27e54ca79ad1368789ca2e6d864a5e08793f2d6439b645c6f8cc96f372604c959cfd0731b431c878d322e3fc6f8cf3345d058d391b431c8686d1c4c49c210d272604790a2302564638b208716f434fd1749909caba0e614e758c11b443c5187f9826691a04a1925b4468da06da36ae86d0f436c081654db32410e3ac6d94619221c4c98e598df03f89f2166bc6390f1be599a613d1b6d397f2d643c282af95b4bc5ad53086a5e45d4329661836621c3c8a31b6aeb525b4c886dabe18728c438631a6a7953034c810f42c8614f4b70db1812d254ca793f4342c8a08671b46a479314fd07e8df2864bcc71a609793f1367e9b66289f1fe058cc387a6f43c96920457c4f953434fd2dc5d0c315d0eca1a164fd18425c31cfd0fe1e8e218e2de43ca18c736c3843d0de93d204868612dc1b49785930a4c4a594330c62b1206198e27dbd18a3840a08572dc618e131c3187a27c5987b90f1be2b6618c50c55d0b20a308611a6f91330a61837cac986384c51b53906487b8c736c4f85ad3d27252cc31b41890626d8c916e9e959574c11d42642726f81e86d98e3888b8df264c30204972643f9921be6a4ea86d2ba608b490d35a2a4ea86191b3123049caba15d27243cc31b43049c8e118e6698a63445)
)
)
)
(br 102
(br 126
(k 9 20 0x6bcb48ab1b418e25d0f0439792a486b7210e2256b17413e25d0f18e12410e27c53a7e52ca789725e2e9922163dc27e8794f25e3dd990ca9ee21c50cae98eb49026d8b58439b60f64fc538c7324234c33bc2a653c19d52ca79b630c2043e992868a994f5756907999257d3f37c52c698a586da1e21eafa7e18e204afaee7086f8be85d49f1562e9233cc2d66092330c14b3049f9de0ef2d69f9be1de4d9920df14e558b689f90d6e4b492310f1de4d9920b4db10d1c65dc34a5cd0d186b49c21ee0ce3dc4b9761ee558b9204650271c61be0c43394e30c918c106fa8654c9f90f246324b317d11703a4949b0918cc98738aa08a0ad2ce9e50ca4946a5392a6b588b96b4f55d06d8ef324332598672ee708b21662ec6197727e0a5a1e3dcca94f36c708df32419221c52cc136c718df1750d036cf7216ce9951c606d8c9504a5b3a1fc3293d6a422e2c427cb336c5049f9be22e778e16641666d8b19c61667b87b8e13246a4709be2e50d2045504192322c194970ce09b3726d8e11be1c237c37d4b27e53cafb0e169186878a707927a324f720c604b4aa68681ee4197730ece8d486d8e11bed39256044f45a49f9391174f55f2d62820ce5ac8350c2354f0dca7a64491aa6cc8da048d3954ca1a4a2464fcdc86714f1be0cc7b8f327e19c6114b54d0d7540df15621c4bad26a42825a4a195f27e9e99d1be2c637c65664db1de21e31ce1204a5060897117182439b637c27cef08714e34cab06da7e1be45c971a658854c188090b228250ca9a1a6d8f314329e54cef294c5)
(k 9 17 0x2c47191b30e57446c7b92a0798df1b45508795f36d5d10f3325a4c915210f2d2cc8f72043dc7995d3aa4a8a55d452c37c4a8a511e3dd0f0879c634c7989f9bebd8c74e45ec11737c7191a368649521ee36c950df2d633c7b8f315452caf89b294c104394f3dc5a49191b29634c48ca18878b134cb69ee6d835e608c51862fc6990e1924fca583254b2864fd7b29c324a98bf31c65452cdb3dcef0798c35ec2de574bd9391912bab1ab227a34cb68ef54c54d2f17b1dea594f43c2ba52d3f21e2955f1431591de2947f8c32346483dcc098d23462aba2056937c2f631d432ba3262a642cbc8df0a331c7b99e1929f94f25e878558df0cf1de37c438678db3dca9a1e0ef146978c31e64f57b52c21e7b8b334c163286468db27a9f8a557ce149434c26247a8628626c2de14f325691775ecf709f16228d1734cf316913e34e43cc117517432463834c548b343c3f8c727c618aa13f3246782ead292854d312865049f98a0cf262ba9252043142be2a8c5494117184558c357c62982529be1431860cf1544c45d5d4529be23c286ba96d3cc2da57cc91a6294c138c19e978a094b37c6289f8b32ee33c50ca78813fd253850d)
)
(br 98
(br 126
(k 9 19 0x30a618b715b1321ed0b1f64fc16725e6388696e398911690ea2947d84ca4661820c970792723a87b132294122306b492e22e3d8c15740a56a4b499d504a988ba868685193f0878ea4b87b1825493618e1ec4c85d05d17e264c106d22e28254ca1a1a52ad61ad24631c608ea35a588ce94f2c652864c58a8250cbaa1a182514a0952dc83064bc6d2467d4ad97d2ba9c82c46d1524e425c3695d5a44ca7ec29b62c646c7d85a50f04bc87ad24b87b14a6f8fb51433ab48439695ac37c9b5041beb4977246a18878a305c92e29c29cfb37d3f16e6489f83045290e63831c5ba7e0c31ad5b1432942943697e6f8186438a737c5f8b7324f315b1852945b93f05394a14e43cc30e614a438b736c22c398c31522ecbb8b73246ccc73bc5044e40cc332dc94a163332435b92c44c863936a09b615f16e6f854a5e19cc29863ec9181b62a4df25cbb93f1de2dcc93ac30c6a4759b65a43ac91a8254c3bc8ba860c13bc6f90f0db0ceaf95b14554c8695d0eb246575415d4d3)
(k 9 19 0x2d27840c933c98b525a4dcaea0638a33fc8b86faceceb320df1b67d8b79a6609390792a54530a0eb0878eb18e5a49b2d61d629c4b96b1b4db17759d3f12333aac8f8aa6246324b4a9e1c22b659c22e59ccf27eb59be2d20d4548eb1ec4fc8f07d8eb1c28d9462365b8174ad9be19e7788796f3ac5e4ac9c29c8f691b2724c819e77833cb48fb36c5b8bf37c758ba264c15155d03ecdf5149c80fb5157d1754c4af8a795f304ad9be14535a5d57d18e324af8fb21e77845cd315331cbd8c93cc37c648fb2b670aba9a89f99910e21e5ec759522ce272ac95329e4fc1d648d430cf4fdad3da0ba084a91b433237aa99892b2b79871436041b49293943cbd8af90f7541532be56cdf1c24e4a18dab1a6a036851175d51543bc758b11822b619e56d3917350c4c834c5d33260a6a1411776e46d0730ea4d4c1132d68cc8991640648621c5b91676645d2a54534ab682be43cdf0e64e4f697d33a36891875a7e564a994f5743049c92f02e91627c6088b8350cc95933d391173046d37c15b18277ab20da899a60df29c4388b16e75837d591d65e4ec96d35a2b22ce8d85e5674e55d3841c2759391a62645951434c5d8c125434c57c878699821f6679be3cd3523418ea192f18221e1d50aa6950f1255a4aea9e33a25e754cc932a0814e2dca08b794f3ec975a45053122ea18368369922644f8b70fb33d3f37c21e3246191728250cdf34c574a18a314f026d3f50ca994f2ba7d8bf0b497b34acea826f8b495d16f45cd33cc50c6990f1431e6a093f3ac3aa574d28bb06fad250cac9356747107f8f31be9f8712a650c4ab123326b4dc8ac8638b3a7e36baa575253850d)
)
(br 126
(br 92
(k 7 15 0x234588b721622c4fcad8a512e06f3dc6f8b73ac1d6458a33ccc90598bb1d616e21a2fd171d6529be618c104f4ad9d66486f9e648c8b8f731c19230cdf0619531e66fb0a27e6396d3bc08716e4698231c3bcbf96730c859c6012925434459e657c7182c4b337c3dcc89de6981564583f94e2dc638f312e2ba759922d28592322e30431c48c9f8a51f631cf338c7d)
(br 96
(k 8 16 0x24628a0ccc703dc250ba5d5b92a4ae89b036a9656ca793f6141ee42c3596e0d65a48704b9ee31c778873244d44385a27a52c9283596b3129a87d9ed1b499031658d0f54ca795b0f722e1a71fc8307b9ed6e55352ca2a6a0b4a5ea789e93556c4f5530615a73264958112534ab4a968681cc7f14b14b5149f0c08fe1f4c722e3694a27a5b4978d98b32ce7b8ef22e09f11221c5d35e494ba829610d2543c6bcb79de3dd3505d13f6bc488dadc8778514a92ba7d93503245d2a42a6d7a6a878915ac7536c29654cf714b53c52c7da7e16d3fa4f4750d9a7e3bc3305f94a1d47b36c2645b94f04389730a6d88d132878bf42c18e0ea4b86394b21d0f30ce305b8bf514ad9530799ee2fc3cd1752c5ac8b8eb1c626caf90f4f457ca78ef2d62da2d69e8da0c74947b85ada54f5351d4d3)
(br 88
(k 8 14 0x434c29350db0da22d0f31c1162a83121a5d8758df0da2cc06f1fc6d10d18638d5f0e311e30d0f31c0b726a63d1718e37cb31d6698ea26a0398fe22cdf1b486830a638971b4eb0778fe25c0a31b59937a5048109721e186638978b73ac5745b9e634c1b44d9be9e8c88812ba9282ce31d5b36d0d1d4c910f22e2fc5d8d314a1863acae86fa6a27a408408d3494869924688684356f35a4e40dab5abaa093506d14a27e0f32ba9f95b22c3f8a537c0351b66390209f1b63ccc71b4eb3247d)
(k 9 19 0xca4947597e22e5acc310f17e37827a4351713e5990224a1546189f87f2b627cdf0599c230cad9762b64fcef1a648c5dc154f71252dceb32411713d2baa287f5bcd7876c28d9345cdf2cc8795b0ad9be34cbb8b30b73ac29cb5a5e43cc31af2be27e30d0f2ce2bea098e09794634c638f31be1b6408be3bc17ce10479d64340da9796737c5384b92343c7798626a1d64f4709020f325c91a1a3bcb70ae9ee1b44bc7993f31c1544c81d0da28cdb0799ee2dceb16f21e69966648ea0504b313e7b8df24422e598ab13e57c0fe1ac3d88919421a9e8e208316e488711642964e5e527a409b65d88b0af90d0da1649aa7a5142ce645530af8e69f94543c2e659d0d504c716318646c4389f9872de3f86191b185236ea9871ee4b8368f720c29c638f71065d8638971866f86384b8c337ca79e618529c5ac4595b14b2de4fc9ab0a30a194279871b4df185186639de21e11e46c7998e37ce10550c71b925c328da0da11e1cc36a9612f52d5b0b34fc3dd4f614eb324a505756314638d3f2a604daba5b96b0da2e60f42793923652a823229a80b33dc6d2be16361c61ca512329cdb09f8fe4bcf313f1e6294df1de6381062ad3f2b63261b4a537c8b01b49e90622c36cf318e5383684935e598b725c4bc6d89f16e294eb3247d05b8be30c194eb0759862cc5d80a86d16b194c9102708e315b12f3ac7d90f02ba7e1675b55b21a2bea098e1d66047642c86f90d0c5910ba0878c736c7b8df1de2b8754c0b22174f30eb0ca4957521a1b63bc716e418e518c316e1ee31cb3246b58194df1de1b66393616d04a5d46f4ad8ad9d69e9416648132475051a7e54ca093507528a3221d4c096f28a694ba9f56e42ac5b8b31c2b58ba86953d844a09020329b63846fa7a1233326d8df174bab7a1b63ac36c6fa6a13e204651b4c91f4a9)
)
)
)
(k 9 20 0x2b2368a5a6a6157d09a95f36c43c5b99e3ad3d0cc93d1b4ea98d12a4683689a98e1e417e368c75f45d81c4598bf6644a91a06797b1b58518e9e9c221e2fc638bb2c44d47597214b1c27343329a9691d6baa7a1547548d3240fe21c5b87b97e608928518b71769f95b13d2a652c1acc4af67546253f1d95741b4928b75a4c137c0a3304f706994e3dc6ccb70fb21e609be67837c69935674ea90f2d227e43cb48b497b5ac4fcb49232967998271837cf32fe494eb0a18da0df18ea1897abe1be4c44fcb4ab20c750c5d21ef69a56742f6034369be3dc7194326437c7997b2d292897837c4696e25e38c75abea781755f2f6ad8b18b58f3175350369234c49aaa626a2f69792552c26caf8b4a5e25e3dd3f26a52de518901fcdf1d64dabe5fc7994b2d62a643ca5bda1be56ca593512f26a58cc0bda36a7a6094a0d3494c89310da1d52ba4fc4f4978d2a96878328871fcdf0ad9532f6b58a59e6754e30f324a194eb304a91250ff27e5a47986999e60852d253ac2862a93f2f64940b736c3f86d53c9a93f2f631c7593d17b34aa59825297211a36cb10c693e2345f8b5a9e31c53cc913109aad64954f25e0cc0cc9790f4f44d42e83352c0cc990c714f34c5d8b395f7544949a95f25ec38833245a48136c16e389751692be4d48794f0f31fe5ecafa7e2f6a59821fe2ea5ba862c4e32540d31b43224f52f0c36246754311e3cc551243a843c34c6488919e4fdd51542a42c461ace34c6d2ba9282ba798b731c52c878d318e2be1b47da7e9292a0f331c6f85f9b90c727e2a8912961be31c6d49433c638bf624a53850d)
)
)
)
)
)
(br 24
(br 66
(br 110
(br 185
(br 123
(k 9 23 0xcf2c2166a182cc8d19268867a7254c758599a52c650c294b18a294b694e10a317e7f8a08435a52f66cc599634bc2ccb1868b4a9c99e37254c4c4d79854bc654bd859bc6a187099e649060e62ac1bc698bf0528412d63896e17e6bd8f3841aa1562844196e398a532443d5307e8b71cc2ba5bc73325230d51562dc59a2e0a53846999e2ee0411aa388bb8fb3245996e54c2dc52a2e34a678be17f21a69c8b9fa30434a5fdaf3ee45d39286b185b9d616d3669f85b8a51a22d4668a750c2acc13fdb70608166cba5e2de5750f1d69cab23f49885dcb70ce88d2da5bad619d4e49e99e0a5324708ce99e97a8a22e43c5152f31ea98978d519208133a9799e3fd4b09199238465c5d8b34bc8b8c194b2c67fa86c582f89b1562a431e2941085d28a5b87534414e04f56f664d49fa1fa878eb284810721145582a56317443cd10811564a85394a5d854cb715314e284fd33413629ca51566a850cb71aa1423ac558ea608ae8654a12ecd78ab0978a52cc608609563f8204758cd14aa192e64816e878a328a58d2f0e108a1753933cdb)
(k 9 20 0x5f85f02726dac62cc15f2bac1a362bec897f2866496e758971f60e616d46c608d525cc38675591713525b46759119d56489a8a4c41666d9631922346aa7e5b81634fcb72a66da460d33f4988d89614f50b43c1367d853853a362dc28a54ca59aa1452dd1b1f930a575393841028d9ca8799e1452dc338a707e91b2944a8b316928a584af9392a64fc5149f8a2b2e8796e2c6678b194e6d8970a32d209730e6d8a314e2dd0f3944f4ac9530db2ce56cac953385130fd2ce4f4539692b250c8785287f21e4ba1609b1466d88d14a16642c6d94e3240bd9995b4feb1631545145564af84d98b54ca196e16e2ee5d89b14e25c5a99e7da5e23630443cc52c6584c595f0c157418a28d2f2cea095905a4b714e6451b1670d296f6752f11b2165dcb3ad6a295916f2c646d3d11b52cbf02ac2ac5d0a11d4c114a334970324971fca305598a2fc6694e6d8314bb8a746c306648bf2b25b82fcac96e36cc10dba7e5bca5ac27589f80a71669f99a2fc6d9316b4a294b27a8d99e7f87095906991b3f4b49b62d250c9c87f1392862ba58c9c87f57c3264e4b087eac6a09535bcd321e5b8394b1a1e46c6084e47e873236a096b27a52cd32fc43c971630c52a68d8628b52b254ce1046ce1504b70e14e46a99e0db2964c45b53d46c609433fd17)
)
(br 213
(br 123
(k 8 14 0x1749736a57440859cbf1a2334e11853542f65489733c4f42354528619ea58a29532da34ca58a2a864b8a594337256448ca5b322e2a29022869887f8cf246352a5abac586a8fd2c237c1fa648df22e33cb3025cd5344388a11024bcb50c93046d0649760734bc43d532dc918a1864b0a7f84699e0a53442e8bf19e30450cc925c3046faba09532467a624185b8b315233c2cc9b0d696d21a2ccb703596e2cc9b19e16e6992e29e4bcc397f159694a58b892f51419a598955848106a4a115219a4d9fa3046a8cf574db)
(br 139
(k 7 15 0x2725d90f0b314f2dd1b0e117e15d4e44b91b2863963344e4bf57cb718a698102af8d51a23345994a05dad23143fa8628638d5f169574879592a65b9be0e31aa9c8b19be19a54ca58a546c31442c899532ed2f33c21e5b94313d2966f84f4df26c17e334b71c233d1b3fc2ec8787f8dd8ba65462a3630458d2f1aa14a0d3176384a114a26cb73f4db)
(br 179
(k 6 10 0xdb2be42d0f25e236648648a537c3546f99e14f4fca98b699d514ae8ae91306f95d20c5f9fea082de978ff1bea09f62de4fc3fc7d8df46d910bd93946c4b95d57cb7)
(k 9 19 0x18a514bd89c945246b786f96f16f35e3eca994320454d1b4bc2044b91b27254d0f1610972c26d8b098a18a36d1b2baa78a19390b7a5e4e5cb04a91253d1b1395755f13f28237ca18c19532863ed1b0a198b29e8dabe302ae89f96f2fe584c08b516d32642c28abf9832de2c2a7b4a87842ca19fe33c29eb690b43d9b0b0ada34c9794364418a7f92f11a2165287596d286648d519ea084bc46b6619e7f8c91a650d4b0304e32a68786d0b091b38cb50db27a192979d6af92ed38b686287d0be57c5290b43c33c6a96a17e33d4514314a54c46cdb3ac12f36c918c9166758df1f643c4fc53cc2a5e2d25b4c08b550c5b4c2a7214525ea79631d6e583725045d2d23e820c6d90f1e46898329427e53d0f335f725c0d14bc9187fa7e43ca99460fb1fe9790f27e4a8a19533024e4a28b4a7e29e5b485a1e4bb6a28221a6752f020b6a5b4cea8614f27e509453f4286d29932f6b090216f2f650d4114f69454ca7a1e2de4e43ad8131e5eca7abe8d85657f29e614d48b4b02ae96edb83ac6f99230437c8d8c514b36c6a9532165986a9431d642c9796a2945fc5fc87ab23346d9130af9be5143ac41ade43c3fd3f4bc43ca095f19a44d390518730c63946789b4bc5987295f12a669130cf36c5a4af9c68d82de978fd1452868db1619e5fc979b625e4fc6689557c8115f13f36cac913574b765c2360c136c5f98a57cff2163541d64f8d514a6f8c999119111b1b6d698325e9f86753f57c362314ea86d52f10236d6918b46d4f2f62c246cb69695bcafa821614fd390c0a7243553081372644b6a8a27e53cb898130aae96ec386a8c90e31fe3ad5f2da34c17e97a1611b0a34bcaf983226a090f2c6574ac887a721d65fca78830468a13ac43ccf3145855f4fc3626752f2b25b5452dd77)
)
)
)
(br 199
(br 141
(k 9 19 0x598df324ff1aa29657cc89b60a334ccf0b6bb64e4a98fb0bb1ca36c6fa9e5bc306a2a1e57c079834a919a3544a8510ea4484b98b0db226af86454527e878a79f6d38332644b79614bc9f94f504d289f9393025ec7eabe2a64fd0f6dcb70608b319a6f8599b638c6987d8b51c6678898e19be36c4bc898ab1b6b49a51436442546d91357c36caf9a616b5150f12f32257cfb14515f4fc6f9c65b82be53cc093944c6696e12e2acdb0df4bc6765c3fc6a8bf0708fb584645452a653c4c4ce8e51f6af87d84fca9ade1fc64966394c52dc2fc58cb09532be4fcb729e6db0e0b743c33c6691353c5587da5e0fb2865b8670a3322759febb89795f22653c6f85b8df0ce7face1fe36c26c709a60fd504a58db2cc7186f58b296664ec9a50db644c08a593943c0feb189b61da704d9a638c2ec5f95b286ca93d0ec3322d24c5632cea29612be56c9e9430e32c22ad4f2ee3786d89509b1c62fca50b518238c7522517)
(br 152
(k 7 14 0x1c63ec28cb19810d98c121ab199353c42d3f1912e2a287daa61872d2644b72ceb59be15317c2a4a9882294334648da0b71926f8648a11527598a2d2c584f4a296654cc10644a95159d4bc2162dcb38cd37c58c7da5e1d627ebd8a328a7f91750c25c6f89b1ee0bb4bc2d243d2f2ce6f8e31452e27b982294d5)
(br 64
(k 8 15 0x19e2fc17e254e119233c5f0b08f213c518bf29416e4a89714a284cd027c4b966284cd0df2fc2cc6f8bf3244bcb51b40ca0b72fc598ab0df33ca96dc2ac5192a2083525854b694cc84bd4b286bd8765992b25c563052c8b90b1ee9796b286cc83f4bfb52b8a8a19d27a9787090b1a6324fd5a41fa45c67a9634a34aecac6dab162c62827587b87597ea28a294b22654d0f0834bb67464ad235a2a45b8cd6c414e284bb14a21a284cd07d9ee649fa0cd3fc8b94550c43c7e84f60d6c46685192ab09b62c614a2dd610b196ea182dc6f976324668713f55f)
(br 218
(k 7 15 0x518ab136152758668c515267861c559670a919a314b74e42343ec6d8eb3146c4b54bc4bc7f99b50ce10a99432825b85b8ab1b67b8431d42829c8b52f650c26c62a966a83147ba8a4f4a196729664828a2d4879821e4689fe1bc30433450c9b2341e43898a5b814e978b7272628c136c6783ec4a94b1e4308890be2c652d0f02f8c16dcd29872965a9aa1f661c38c2b90b2863aca28f2528a0826ccea8a978d530252c74d4332497)
(k 9 18 0x2da2c6a098116d18a37d3f19d3221aa6296d5141b63545ba1e2d46dc629460e357c518518eb34d4b1a52161d669adeb081aa834b343c36861cf70db3ec5b4a59fe5187b8d351434c6295f3ad390cb8a11923acc532613f28ad299930eb687d96919d346c3a161833fcbf9f70c1936d98eb316326bb8879872deb389f90f2723ad5b0c952cb31a9185314664c8ada1823550b58c21e14b6a4db1926296d54d2f09c85da7e52ca30629fe36ceb0eb5143acaf8ce17618a354369f63acb550c43ca294131613f37cc52da57c28c514a7b4a1a52c6c89872b26656d0df1d60ce0eb28d856c46746aad26287f8df0db2dab1a16978a0828cc52be4bd4b0354e343c5a85bb869fac2028df736c9b10f19cc28b698545c21e3fca333c6bcb39aa9c8759632721362d54b14b27eafa8711843cd796b514a195f10f0b495f2dc6d88d19275b6e25e37c12f5b5452be5bb0e1d63ec2fd2f19e14518a42c9f96e87aee28a604a596f59c2ac4d838d452865b92f055a162dc6a9be8b85b4698b69c2a2887945564a59ee0c565cc99632da57c3ec7b93f2960f7514ad94b2cc42c728f71a95b5634bc64c6285b95f38c34c34db352c43c5aadeb0852cf71f643d3907d94645ca287196aa18314698ba584529430d899d4bcaf943324eb25c22e2e8174688f737ccf14322e564b70d136c2344508b9392dc758f71b63a816e6f8f726c2f9aa13f2dcc90ab21e13e85842cdf21e29450ca796e21e28c699b633cfb0ab394296b08b711750ce318516a2dcd88d33dc284448d108a294564c93ac970a5cb)
)
)
)
)
(br 227
(br 141
(k 8 16 0x12e11725c728a91020862cca717c17617c6f9852a61ca2a48d2dc2ac7f97e29c730ff22e15f204728fb16a5b8a726c35a6a8d49c23e843cb19456e4d28d296f30a5ed5f0db52c51437c7f853a5ed4a820811921fe3848316f3154134a1fea586f97b1feaf8db6642dc6d8af95322e52d3914b19e5edc511716e7eb0215f1be286504a29fe5b92f18b45c2a44699e12a1b4d50ff32a6db22d3815329e6d8bf1d629e7da5e59c3ec5f8a1b0629e679fe030ac6a294f2728796e1632dca98cf1770c950ca58b33fcb392e0cf30654cb72c636c6a94e518304669b63941b61b6678bf83437ccd29436c2dc6d92a37c5a8a5354890514ff0cb96f3fc5f9b633c970bf16637c4bace0a333c6a8db29d3f)
(br 152
(k 7 14 0x45c7f82a4b389f226858b190b27a56d171fe19a44d5f05756729e5b9175acdf0a096e2be6f8ab05b96714a648759823dcff0c948c5a47f94534e8b8b194542d43037d432a62d47bb621fe75830eb89be2da33cf7061ca30de5b9d6a28216314cb96d5bd452b68783dc5f8eb5146dd4319e57d3f05b9822fc0e640859166254c90a327e678af94319e8bad216d2dcd987b992294678eb58d2f11714516a43cb72461c62fc4b8f71be6484a8fa294d5)
(br 174
(k 8 16 0x9e9fe1ee649591712d25143dc6fa826a8b882bed498537d411455a45a5592a653cb71690d49aa5654530a4f4c110b27ac088b8df16e0f71c22fcdb1aa2dc649360f71be53cb71b63546710b1c219d6b45d93d0df334a10b30ae2dc4d9921922dca0952408648b7614fd09ea2e5bca994127e0f71b718a6f84a9aaa089eb4a1ee33c5b8ff2a691b521172de4fd6933648d5913f6056b1171fe4fc9e99d30a13f1fe57d7f2ce5acb797b19b27ac2b521fe2dc0ff6a4ce9666ec8d1a9355e905b9fe36c8046699e30a6abb216e6a47087501cc8d1233546db525988bac7088284668a93dc8b8ff5046945159956539)
(br 75
(k 7 15 0x1fe36cc086f98a2da14658c3444f88137d452dc2ac718d557c1c6b194b1be42cb78859f64fc16e2ec609b616a304d514b324f70628ab26c3e8a519a2d4688b68b53043dcb73fc0b75a4c929658caf8df3ad430b51d643c2d43dcd51be50d3f0c10c136c28cd552d610c51820d12dc628c113e3ac8d16f2be4fc678ba1171fe5b94a0951827b9170c50be878a535539)
(k 9 18 0x2ec558a097e22e2acdf0b31a2539aa11a12342c5d2be6787b8671171ee515593841762ccf70f71a68b90f07b1564fcbf0ab14e3dccf36c33c0be6f86f17e334679ee26cc90eb14634c7b9171d92dab18c98d31d63326c4c8b0e322b48bfa1ea286a8b695f286b190f143695392dc1ee22e5ec5b5452c65ba8614b43ccc8a59d6352695452d20e55a42dceb1e914b1ee3ae013faa2b3a16626c2be468db2a46dcce92a0be4f4b513d33a66b62075a8257c87ade286d287ba96b0a5e0558a93243322a4529b61666493e0db2ec5a8de7b9171630cd2d2a0869a8a5b85b8a594f2865d8b514a539fa286564a095f0d30b73345486687114e2fca542c1692dc52a824fc2954533c294669fe1430ae0deaf96e0a29423985f3dcc937c12a648bb07b8eb2dc678c197e9787b8a73f42fc698fb18329cdf0d294b282548951043345f8146598bf3dcc91432d46d09fa5e58cbd97f2861a6334649fa10f1bcbd9a72dc6643f59733ab485b92f32e5fda557c50ca586756772c21e4bd6f143694b19452d2bf8514a59ee3fc878a5ac2c19b70690215215218a4d8eb19a5b83449b33c0425188d18727e0bf2a4469fa6c56307e99d2fea287ea7ed289794342ce10ab1c236c4512f30e6945a49ca862c62cc6fa8217e4bc6fa966a8224cd16a3042d4598c11b62ac519ee10c7503d8b70c21bc3984186e33462837c378be1cca90da16e5b47087327a52cd128c55817c6f1432b254ca28cd2dc950c52864d99213f3dc296cc9690514f732466b3a1ee3344f4b56c52f0a79d63dc878698f750c5a57b2c65b850ca094562c2e2664a9104368335b76c4df042c8b93e598649be0c9514a796e28652c6994e7e87e9432f625e37d4b14b33a64ca197b69561205b5)
)
)
)
)
(br 241
(br 3
(br 141
(k 8 16 0xa093f2fc38d4f0a7abe43c5f9832a64bc43c9f92f36c50c518b30672fcff69c2f8314db10f0e11fcb78db27e34c7196e08b2de20c4d8e30fe5b84d9566f828c3f8cd2dc6d9fecb81fc8793f2dc2263ed4f0be6785986b0be7faee14f32e4d85b8fa17c142294db1c634c3fcdf0ec36c5586d9aa0e32dc7f8cf17e529120830bf2dc6dbae16650cff69d1709e8db4fca192f2a611717e33cdb1f63ac1fc559431827fac60979667f8d537ca707b1c2324324ff0ff1132cc539bb36d67)
(br 152
(k 7 13 0x54ca28a98a327e3ddc513f67433475842c548be334c914f0eb5bc45d6927ee28a285b95f216e294a18a2fcff4bc19432475a5e2fe7f9233041767d8a2887a2e2bab39be12f2dc5596d19260ad60e31f63ac7b96e48c1be59cc11ee7f86f8718df17c6689b3254307b8630f726cb72461f638c7b992294d5)
(k 9 18 0x4fc50cc29af316b786685f07d8f730a1eee5ac61d63dc8793f3fcb70d50ea72ca76dc0eb1ee9783142bb6e7f90f2dc6f8708754fc53bae0ab13621a3e96e10f32a1046295f2dc919aa16e7082ac5f8f721e5157f0b75bcdb08796e7fa2e0b19fe1fc8793f0f721e4fdcb2dc2f87d8eb24645c7f94ebb86f85f1c23fc3fc3a9b63256711705b9be38c514d29eebf8564f71d6b786496b4fcaf83343e9ee42c4fcfb12308a2cc649d6db8668e1192b385b9171c6bbbee1ee34c71837c198e31665b845cdf26c27c5f35419a504b742c1ee334c12ac1744699e18a284688c109f0be26cd508a32e5b46a8c112f282858ba6d85986096e12f314609b62ac28c28ccd1d6468608cd19e2fc5a88a19e2da608792162e9fe25e50c59857d2f28637c5f14b2866689b32432e564712c616a19275abe0e51b697a165292e28a4fcaf87b89e96d2846bcd29692cc8688685990d1b49e95f1b6d885b8db8044fcbd8a313f146b494b2becea5e1763dc878a086d37d6b07597633426c6d8d308216a6696e1d634c669bea186c475a7e54ca789fa5e2f6a194b146b08708b7069a2e296878b19ee37c5b9760ae4fca58df09b2dccd0b7136649fa408688a299d27e57cb70c52be649713025643dca29592a653c3853f3545a4918eb2be608514b893e37c53cb713627e604b895329e56ca2afe1929e9851230afb525a481302615bb1690f75042ce648db52c1f466a7ece87b8cc96e1b55c4cc9b6605a73f43f4b48d2865cbf97b674bbad266459cbdb52a298117f54c5a53d0c5ace5dcb78b1a7e5a47fa82b58d293f08b9fa5ed2305b9531c636c7f9661150f13d57c2f65fda930a58cde9ad8441525984507fb52b1a8234a385594e55d)
)
)
(br 179
(k 7 14 0xb71122343dc0d3515412dca59462d427e5b8df2840e25b92a32666450487a8a07f98b48cb725eb794b2044fca78d4b36332d784e4bfb526755f29617b1469c86f9b32ee7e8d55043f41febd90b19957c548beec8bdab21fac0aba0b713e294af9be0fa294d516f32257d2f0ff27e515434c419234c5997e1fe6f86f8bdabe28c5996e8d86a8db19e0a5354679be2866485048788d1023256d2cc97)
(k 9 22 0x33c6a8759920c536c4099111a354354c9282b686f8979923547fabe34ca185a4bf92342c8d95f1f621e1630ae5194311256471afe16642ca29592725f95f27e7f86bcbd97f2de7f95f17c57cbf8fb76c0c53fc6d8bb2de48c3855f1832fe9fac637c28c9f95f2fe314c93ac216bf85157f2be50c9f9fed986ec97b462866bc98b2215938c419630c2c9a9e0ae93142ccd0df60c898c182feeb8ff60d452b21af5bcd2a7219e20c7fa7e87887b2214f564216a794636cfb0ff0e32fc89abed396e13e13e7083856b14a678ff0709d646c1c61fcae9d646cff19e18317f564c8a8a57d0f0cf1fe9f86990f07f19e43cc92dea796e0a31c65b8d305b8418049e99e12f2dcff0a32362f64fcbb21e3acc908a2b85f85f96f0fe46c7d8ab166146719fe1c62fcd51a614a6792ebb816625c5d9430db52d8b052ca2b4ac58a28beb79130e13fc3fc98abe0cf2ec27cd35ddaf0c298334eb18b32261fe42c9c93d57c3547e92f5dcbf0b1a1e25c384cf10f38c43cff1452d218a57cb714a10f334ff2b26fafe1fe27c558cf062cc1bae33cbfb4e1b63943b097a9643d596940bf16e2f9a63fc6db7602192e2fcdb07eade698cf58c4c50b53d1705188b1526485189b1d42fe27e2f94f3f42b254ca2a1e2f6a094b4bc25e4f848db52dd43204504a58a0ade4fc3f4bda7a0fd43cbd89f93d2e2d287e95948c4fcd3a82bf86957f53d5d14f2723ec2ec6d85d8b53ad430c11aa204d325c2824f49faf62a40bb6e46f9413248b8ff246a18d34c4f7)
)
)
(br 123
(k 7 12 0x6a87516e32450ca59452045b46994325c3547eaba2869881fa4085d2a4668d518220835458cc95b42d4409c20b317e27cc93f4a18da12f3243a85b8cf19234ca192e12350c67a621c23046f8c95748309519230e13f3f451b3225e29e7e8a330ed29452044fc698eb25c2dc2dc549fa304304d5574db)
(k 9 21 0x528408a91662946a99e19e38c1bc629664f8ff0a2a1e48cb48644d695925ea78aca722f65bd41286c593f05d8eb2544f8a317e44cc5087a9e4fd5f0a19d646c3a6758bb0a0ac65649c97e9785b5452a6878758ff2050c233c8597e9f87f9bf1c62ec3f98b19e37c5f10b06da161b6758c54fc3acdf13f13954d0f5fc4bc5f8979914c44bc678e346c1c65657f236aea9e17f2c646d2f1b63349fabedb862caf88796327e17cafb6ebf81455adb72725652f0eb1bebf93f13f25eb797e10b1029793f6bde70731d615d53c8314f17e44cc5087a9e4fd5f0eb19e38c3ac85a8248c7d8b48d9afe3ec759be1772369f95343c2f86f90f57c7f85fd6321e102b49451855754f6ddd72dc1526785993e25e27cff035ec1991226a28c8aa6878df0eb2163fc33c5da1e9f95f2dda705d812ca99927591311b1d628c599b642c2463acdb0db3067195f4fc2fca989898325e46d4f0c54fc2a44fabe294df0670d62fc7085d1022724fc8314529e1fcc50de9695049895d272c595f3fcb761c30425e8597e37c7f82fc3858732248c410c90a51c23fc69b0e48c8317b27234c9fabe28a44cdb2dd6708d8ff4bc8783f8e3176a78d994f2fe9f82fabe2de4fc27e56da5336629410c91feb68d32862ba17d5f69c4bc528bf0718eb53c25eb1b5e18a5f9fe0a31665b8e317e34cd50af883294628d333d770e313f0dba9e2fd6d0eb19a1925f98a57cff1a52be34cdb61c57c698db59c9701ccbf27a5489512e0b23f48596616e27c28a5a4a196e2acdb9be3fc37ccf20c34c67838c6f9aa17e7f8cf1c2db8da0a096e6f92319e5dc7086f9fe628379bb2c614f2dcd32162c66f8ff57c2ec728b194f43c34d450a514f2dcfd36d17)
)
)
)
)
)
)
(br 102
(br 90
(k 6 14 0xbc90b2865b49710b29d2509f99e45d1b13f16e33c698a58d32829e9e64bc0a552cac94f0ab12a9e9e64bcf70f31027e82dcafa7e29434452cbf9732c21b46295f4fc4bccf0b9b32ada4a708584b8b1657cd5)
(br 135
(k 9 22 0x9f8db1be54ca59390df22e254598db504709590da8c933a3680ce6953f16e6d8d346c36d7306d8d516e324314648da16e44b526055d0b114a234d28c95c4272509b508f142329027e8c11a20b7059b4a6f821c4b8c536c58ac616e58cd88c533c7f86d9ee5ec56c529c225e33dd50204df1ee33a70b52aea825640cf302978d53847e8679c69f84d8b3083184518329913454b0142645933f4af8e152d534341c657db90d4aba2bade9922c264cb1b2204b8876ac518d136c754cf192a58bdab21b61eeb18ef1c63526f4c90db192a5a9e1de38467aa60c094b33ce11613fc0db6e54b3dc6f9534bc6042a6674608e36b4674951a212a34446966dca729288b89b0a521c4f8ae8468a533c58810e7e9426d88d8fd644649c616d494ff07e8c10ea294b69b67b83f4a5025c98992d49815746087f8b13626446d9a26f816264aba344408a53bd3d07f90b294314a7833cbf4fce11122046f42beba91b1aa6754b2620729e8f21aa3bc5b8b10f2c886a46a56137a6447927a2942fe5ac9790d3626293d2c41de36c952054111b2826c497816e68941315611aa0b09a2a595d3624c59d234e5)
(k 9 20 0x52c52ccf2864c453923091a7e34cb712317e1e61426f8e14347788d0814f41024a87d3954111b1c23cc5885053d3dc5b99218757c3cc868ce9caa593108d1ca46d390755a91c26e4ee96d33a1e6cc83fcb597f6a55d434468529991029e82ac8693d2c4409caa087b81dea09733dcac9814f4c91b41be22e3fc1c26d96b1b13fd631e61c25ec384bd9e63553f4342b64c4ae9be9e85f9de01de4bb526293d2c43e8e13954105b8708f35cd17079aee36cef29e69819e5089734a6d8ff06290d694a08a1156324e1053cf337cbb89ca2e6983fcb11c2204528438a531e9293d3bc1de26c831a2a1831e7991756c778448e133c7f977192d885dc67a2e2b245ca7192bda961e628236cd294310d3cd1706797b3cd3f1fe919461c617e0df1765dc708ef504af9e524a7545cd0d2844348929427c13e23ca597336cf717e38c22e29cb98b736d2f0409b63cc5388b8b734c559be59803a2e61b4b5977112d497157423663c648812e6d69715b43287b8b71de3e8574f34344bc5b8bf1de62a8236e4e4c38799b71c64183dcb109e9393dc539563bc2844d8ef324db0db3154b0df17e38c5b8ef57d3f039852d5d21cdf2ee0d318a57c871b6778176b19b60b318ab18b18a531e2054b2be6f8ef0a52d65fa2ead85cc8b13e2b60bf5754b2865ccf32be53c2dd3f2161462fe294308810ca324574a10a554cf72be53c0a10f247a8211e57d4b28653d1736c2ba50c284db18f354f72be53ce348cfd)
)
)
(br 134
(br 160
(k 8 19 0x1b111a67834a204bf36c09fb8a87a5e5a4cf2944a80519be4b85197e7f92309b2467d87d9e61fe758a12dc69832e979433fc699561671e49799e10f21c10e4b8439d65086d36cc5052cae9661fa4bd6336c6a4c88878b19b63edb1029d632966d9fa1a6a195d394b10cead23cc7b81cc1365baba1364b9be2466d98a1762fc148b32940b68da2dcbf1b67b82fcd33941fa2dc4d9131a629c6d97e6f8b489513618cbb0df31429c918ab3cc910c217629c62837c4aad2294791c437c3c82fcdf244538b312a3cc890b994612c528fb2b61b67b8f31ca589aa0cf1a63ac6b15b0ab5a42a9b62ceb58a502a99e0eb0da154c512ab48b1b0e2942c635a7eda87996f29644c698eb19e45c6d856c75a9633c33c75a7e33ab4b1e0fd2fc8b8d319e2289f8ff18a33c7112f19e3fd635cc5ac45cfd05b86d7147e8d56a43f569574e1)
(br 200
(k 8 18 0x650bf15f26a6789a9760fb25ea18799234fcb72342be3aa9a97e50c2be48d3f26a54cb7294d11692863ac878f225415f4f443c91a7e234cf02fcf3176146678b7234d12a427e57ca58ff1f6978d303cdb723434ca312f1522dd0f0699e6759a2588a1058ca32be3acad95324652cdb06d9be6983ec83189052528bf1a6052cb9b62799221beb48799d6469a25c85b837cd33cc718104b11226d9fa16f5d40df6c451a2e14a7b96925e2eaaf90f1353f43445987d8d32e45502a8db3f4bab6a1612fc9789aa1eb9a961a63ec4bd5f4c4025cfb65cb39722ccdf0a32dc0b937cd345c3ecba94b2ee7b92350c0f71e6b99893f4a18b710f16e37d5f4fcd5)
(br 180
(k 9 17 0x1310f352c34c7d8ab57cdf0ac94b3cc564cf2469f819e3143046a8cf166314973ecdf22697860d432b210e978979592be9f93d07d9a21b633c9198a2b9fe068abe60828c558d552c9f98a878156354971e697837d8312e3fc97a7e19331665c87a5ea982845c9b63f46092f4f5871d50af8fd38d0f1a61fa7989f8f33843065f8b312e3cd2f0aca7e2b2758d315f4f4cf06099e2cc558bb0d138c728799c27faee07197e9f82cceb176394609fe2fe17ca78eb1fe878ac8db1a648c3846aa1ecb8204ff19e34d770e104d95333c3acf31c252833cc5182384494979a210e5f9fe2fe50c758fd1e69184fc6994325e6a8d105fbb26d4ce9c2ac8a198b2fe4f452cbf94f3fc5f98719e0b33ec53d87176979b6e383966ecc49132fc6d8d353c3fd3d0ff0918f325d972ee1a640a9633a754ba9853026b55912f2be33c87aa6c794e14b17e798608af94337cdb06d88d304d30aca7a67837c69a9650c2963cd4336c34c5fa9e6a89e8f329e1a6a18878d3344e30529be17e4f4d31b67e82fcdb0a797e6a8cf0d31fe6886986f9231a6c986f9fe5c9ca0ce9b12fc6a8d152ca18d3385171ab0df8cf64c3546d9467d889864c518bf4bd4f4c4ac80c51a27f8e14bc21c5195f5d453c519b6564df12f1c25d8eb24645c564d350c1bebf8d993130257c5194360c978674d11c2355594fcb7)
(k 9 19 0x25e37c60ac6d4824675a86ba99d2ba0629f648c60a7e4d41c24fcb10b15d5436642e6ccab20df1ad0f2798ad8628c13521e4db2ee2c21c687a466a86a8d10aa25ca50a718a5dc5f9c20a53848152c3063dd7f1e64bd310fd3321be9889881aab58df12a6b4c143caf9230a53f5630ba9820a78bf3cd171fe9186aaeea583cc45cdf1753fd4b56d35060ac23f46f8f31231fe3ccaf8df60c146708af8fb33c57cdf1fe3cd2f0fb15648c2ac608e33fc2fc6f8973cd4b10f19e3cc5b47e94b354f74fc2963dc628d13fc764988793cc34c4fc9194622e1ee52cd3246488b99fa6a87e94a1b640a860e31ef17e3eca51ee3165ac7d84894a799820df43c1b137c97a1e2fccf05191a799a219e728c09891726d87e9029eb4a0df1aa628d11824f4d286f96b1ca3ac3cc7589898134a5d50f2e69a95f25e1be3f479a7a0799531f67b8ff5cc3ac69abe48d431815656f0fb246bd8e381827b9e657c8ba6a0d545d230db14a2b2314e11b13545502bace15937d171771c25f8461be36c698d88d50d67b8bf6ac5e4c28468468b1304628469aad8853cdf17e4bc7f94615f4bc92a1e0a98ea394689b62c4799d64b834ce50a5384810a192f3fc50cba92322e4bcd510f1d63147e9b6da83acc29ee1aa45c6d97e0db2fc36c689ee978708db34a162baa1e177694ff056cdb1fed9b62b9a961e6394678e10ff28c758fd16b25e0d53dcb3a9e5650f1672861a2aca460e118235453b9625cb98ff52c234439b739625c3cc528b91563fc608d552c52d8707fa96b98395811aa8786aa460a59be2f6679822ee709423681f6608eb08d16e689e636e5eccf20c4bc48871a1e3f41827f8cf3ad5f4fdb9)
)
)
)
(br 158
(k 9 20 0x3e2c28eb1b6332182312144bf5a433a62569332469a226a2a45a4d48ba12e5ec57c62caf92eb491a332b39920fe11e9a8758fb22e3bc8d8e31464e43124d4db0ba6f97e1362fcb30b10589691fc1685d2fc1e4589563ecbb15f06da36878ef0418a314e2f9130e621d1734c43c25e878e32fc698bb1d60db2fc2fccf14316269a8202082d43caf99e05a69829cbf1a6758f2548b48479312ce5f8970f20db2beb48792163bcd32e401d37ca1ad234a1624bca1ad27f887a160b31444b8291392fccf344e50b108791b58c43850c69962b486995f152a09b62d26892a0cf52c2fc67a7e2ea26a29c5994352cf70598af9b53fc85a4a0b6a7e59cff1893dc8b9e619e45c46d0f1ee608b382d29294b1e64b9313fc46d0f14b21e7b992718588d11923dc304305173ccd30cf2a615231250cff2be978a307f93552c6992f3cc3fca18b6aee4fcaf8f31754bc25ccf01acba966254699e661c979ee64833d6914e3dcc13acb50d30ef08b22e699e638c2be294df42c4fc1a6479de2cc08119d46cae9b68792f1de1de5755f61c1f654ca2a5e52cb98b99e62fc1acb989f16f25e758a51de6d8758f32d663cd31be2964bc574a5859ae66d8ae9be9f9ee1de0b36dcaf98b06d3cceb5dc09f2ccad854a7e4bc5f9b613f21c529beb3992031ebb9628b9a603996714e588610b21c43ac910ba5f88b9a6052917644bf2a4db394fd)
(br 126
(br 98
(k 8 14 0xc9162438b727c4d9be3940ea1ca37cb10e217450a825a42d66f8ef1ca36c14e6d9429f86d827c8737c778b390f34cc91b416e0d52dd0f06f2fcdf1a61a6354dc81cc1189f09658a820a32dc538539621c56936c0a71e4db1412dc10f1ccb714e5885139421e6d9925982dcdb1ca18934c2b653c53d4b28c57ca78bf34c5d9b63951708b8b705487921c5b8321ca2ddb911732e2dc649366da1e9186f86f89188f14626cdc85055d2844896e24634c7504d9422443c90e6d828d3f36a46c60c9785188f1854bcb32dc0732dc6d9422a4ef324eb)
(br 100
(k 8 18 0x5f88f1466d8d51e634c2ba6d8af897aee758bb028cb315626c5f8ad93f5b454cb69766d86d2be35428254cb32b62ec709a6878368368ce92530ac3967574295b537c071cf32a6cb9be5589b1d62fcbb8d33bc870d30296c29de14620c7989f4fcdf1d61d66994227e48c698eb0919d6408558d33bcb901debbb6e58c4198b2ac798eb07593e1acb98a948cbf0479e64bc4f88309f62c699660598ab2846b0eb1661bd7311e142ae85993f1d610e3325086a194810599732ba9f8a55ac29634cb99d64fcef36cf704d88b13e6f8ef2ee35409f514a09ee18b1ccef02d2e598353c2fc4da8254ca34bc504a992f1a6af9d61422e4478b39060c196d1cceb2c637c41abe9f82be26c479d69f90b1e61d6a795326a34c87a461b91af4bcb6a8a34c6a8832ccb7)
(k 9 18 0x2d20b597e52ca1ad256cdf1ee48c528a582c65a491912589a62a4529ca1350a961492a961deb484487b88f1be458ef34c294779c679816e1745297e6f8e542c5a82d4589d60b5152394c285a4a11b42a42846d5ac418de14219d2daa09390a91625a5453ac43c4595f4fcb70d29be3ad3510f27e08a164a90da162728c2a2e0592a42c4759cab98c285a8592a472b125297e708624ae9723125397304fca59f659cdcb0a2962ec5bb3a72814e7283893e2dc708b334c8585895329609f1562cc6714e718234a53850f05588f14e7288911b146174f34bc2e461438966296234624a515cdf0a99430e227caea467bb16185112c888d2821711caa09a511a5988208b8c5b0a1944fb0e282b697e13f135362329456444d4dc91a0a5a2e6f92f17eb49720518e5504698512c434cb911a598da0e14fc5b90f1a617227e1cc6995329e2dd890d6574df043cb115d29653c8d97e538528bf26a4386f96e71abe6a85b81294a142ad8a59d623c6e44094e2ac2ba8b9670f31422941e41e4a1282574a94fc2be52db925e184eb04106d28452ad25f8284eb34c16e28c9f94e26c56c9f97e0ce82acb31f55d10f1561f5715043c9b906f8a71562ec7d5a4b10ab03a1f44d46f8f2529aa24614f2e63c8528ab14e5880d4b13842e656c9a8f20e63ac9a9624e45a4e1674bf10f22e2fcd300e9121e4a09fd35413f2fcb11aa4885583c83221e8ab1e4b11c25f834a9f95b2fd9d2a42e63c8919762447d394db)
)
)
(br 182
(k 8 16 0x1430c93cc708384df2be246a1821e6f9436256315b4e41be5bcf6b722d41a246b4a1356e4d2876c6fb72695992f2ce9410878fb6e42343cb4a50539514c506656f10f2c6c397b15b4e5b91992625c4c932227e1443e8b51924e4d488db224c46e4d28d12e26450f09f8db2fc878b71a62625dcf713f385730469be3dd41514d5075856d35286b1b7206d07d9731e657c5ba7e4d4bf384664664bdb72688d32d43cd9118506086a6448d0cca7ede9924e525)
(br 62
(k 7 14 0x1697121e1be0cf52d0f1eed483c971674989aa05d43c7d8708df29621645c37d3f296ce9313556906a8491e4c49791f11c241a6b59d2f227e44d315a4e50b1494fa86d87d8b73545d8f71d60f76a4b49c22a46a4549caa08a1)
(br 174
(k 9 21 0x33237dad5a450460d690cebdab58559e63e25c8a97645a4bc9a90757641722fcb384fcc3ba633cbb96746dd932444c5dc7e4eea82cc8b3b52b58ec8c92ce6f4d49313cc6d0bc86d36c5885897e52cd29820e11d636a721ee4e4c38488c39a657cdb19948c3dc314df0df2445d19d16e3dcda8895c443c45c9f9bb19917f6b4858dd9ad2964fd9d36c65d590d12dcdf13106798a42c5fa7e18b1b64d90b45cf310b2d66ec6f9c62b2314e15a40db5a4d498a3c89f8518a990b25cc384bace2dc1f66293e344df10b16b34c514b738c36615c4b8d137cf314132e5d45acd33dcc934a6a837cf30ff19e08728c4d9e6648758a09712d23ccdf2dc3bc764ff0eca82649312f28d86959d1135a4988505676a56b1ad14b5a4c10ef4e4145324a0b161044026d4d12622e452cce8bb1be3856928217226cc9074504918c91c2af85c8c97f41230096b192174ac8ca1664fc45d6b1920399665f9132ce282b584b9926f8e1314d523409f16217f33c971b4b39be2dc57c7b85ac4ab525c50f35418b53cacb6a57c5659d6942e9f54d41b330ed699937a9f9710de9810d15dd830369b65dc64a961972ee6d54b53ca9ad29282c45c8af9aa37d3f2a619d30a8d88d9aaa58488c29620b16a4c5152a08a581fe62ad25651b3122d25643fcd28aca36a5935262ce85649883a6a4c49aa3e29c9f506a43fd1b27262bb235541234e5)
(k 9 19 0x19230412f166d68d33ac708ef06face45c2d62c4c7c02175412d20ff37c698e11691c23acc7b6a35413e4382cceb1a635497325ad1b4c50459d63bc2fc698e31ee6abd211429c5985992e5cc11643d2f22652c6981fe3887f8b2d699280466470b4a629a220443c4884d85d92238c5383a1368b837d4512268814b33caf95b2866f8439b11a2778799d6dc852ca19be3bcc93153515212228c87837c2cd591c42ca8a528c88645a557c629bd2d248c354695232be5a43bcd350c34a314b4a1ead82d2528d12c20d548d914fd5926a17743c2f2e1b263127c57b30e2867581a2314758cf7c459a5e17e18a41a3612f62c689aa1aaa1ad23127c4e3bda0ff246628a91691463c8d52b2d28d4ac2020aee45c68ad2c8a9630e14a8145baf63ac57db103c86c52331e384c528c3f959695393940cb992a195b5a46095903bcc919e2eeb4b22a59351c22367b40cf1e6d899248c60ded52c0b2ec8a14fc57cad8798c93daa59715a4c50afb723046e4c54e525)
)
)
)
)
)
)
)
)
(br 110
(br 126
(k 9 17 0x13e42c67146146878df1392dc0f248d1716e36c1be9e94b43c7592f12f1be5198616e3ac1ccae82ac73204f70c30b702b8e612c4d8a728c8137cc902ac5190622428c33ae63685b8db0558b764cb4ae66050d03690661827a360db2c6cc97b0af94f28654c2ce978710ce9eb32b7828d9937c0674f4a7b32d28b1ad24098e14e0b78a727a39b325a57318114e8d8469862964f55d304334638db2d61632d26a49f98e2dc3344594b30d0d1172163ac6486383c91661b0a1b630c1ee36cbb0b79a557c6d98e9e87902f8630ce1ed993348105d19a36c3f8b73aa0ba6358546ca501a92dc811162e85b8df1d6468e10db1023e85192f1b661b3205b8db174a9139236368dc986ea8b58db1822dc3eaba06da7a6442e98e37cea94aa2826cc71c60a1a5e21645c5285929cbb19a0b322e6a40fab1a164098e708352409c24f8b4862cafae646d4110b4fca996e21e2468b8b730cb50398eb0c75cc4586488b46c5d05d1c42dca592f18213c5a86d8c728c75039b5a26c528fe14e0868ba4d87f2dc618a51e4c5)
(br 156
(k 8 15 0x618da2a41866a434d3d664452b203d9826d82299e2dc5d0451527088b8a91a63045b8e15741d65b96b22e0b70a329cb59867f8638638d31b61ec619460e20573020f4710b40d358cc78fe2896e7085d8a7071176558d313e0e258cb70ff2345d25445c6786784b88d2362dcdf1d62e829c639462dce13142d61a60acb8e5b8ab31c4f8c51c2c2b7a0db3040df4f4c70f40c20f43d8b58db3053d0558cee692a0c728c5b8b2d28384619bd1665185cc7b9b630c4683998a6083aa338a330c5587f182234629be368304f718645c2cc9ea1e13d146619be095156618cc982acaba3a85d8eb0ff18d1e4ea8e228263cd28b328a1455059d199164b70cd12e6f8a99d537a236708c5614a5)
(k 9 18 0x6281d4665453fc7198e1fc4fcfe97b1c2514f70ff2be48ccc9590255a531a12ac09ee29e3fd93332b48b6af60d334a2d4f70fe2ac85ade332a296e1861453fc618db18a1d4c719e2da5643faa197b5a419e4ba8a7b82dec297d5a4cc83265ec7fad2564cca8657c3dd4f694294678528953858d199514b74bc574408cc8ba31421a128973325144094a1d4df0db0bdb4a30cc6864999186a28cd3fc514919ee28619236d3f1a51d62ed4b19a1fe3840953245d36c7585496633c25cd28db30d454bc1b630cdc8c73fca08255a528a9798a14a57ca08c884a9590f71d636c678ba12a24b32a289797f21657c7f8c8ade5ec42c59a7e27e5bc618618835ec3dc25479295a537a0f26f4c51b90f708112a248611f62a46e5916654550cb707d0f21142dc698538b72349504b8b73242298a04098636c235170c7384664d494b28a1b4ff2541cca50c294a4c47935a38838a0114a3341c467b1a06d98b1a633c6295227e5cd930ff52d995145d1b908a0ba4ab228d82343245981ac6d30c19e3248104f30c3556423646b222d22342a44686a34c31ccf0a92dc5d66411a61833c5491a5b8c957409f3348d0e21e4067886cca8a19e668ba6283881e5a5434c2835102529bece85b87f03d8f716ed295d1c43682863999230c2e64c48d95d1f420c519865b91a0af8830e25b84b8dc83e8e25b89f36d8d0638d6184538da2e80619becc9a9754714d4b7a352715810df1ee468da0f40fe6d83dc8d8c31fe3092a52c6f8d687f8419b63245b92a1eb4a2361c54f56b5747506737227a5ecb9b521be36c6194b08d37219c30d6b2540da558a59862965ac9799207d174db11599009713e2dc6b0c226cdb17442c8b883235992a42dc7b84a992aea8a1fe0753fc8d9b62345b89794b1b64d84d8b72966f85b9d61be6698a08589f4fc4a96e1461b4c32d4c1)
)
)
(br 126
(br 185
(k 8 18 0x43c5f82ce57c36a5e2ac4fc5494e5f8c310f14a5b9f604087f294368ab31c5f831c6d03f98e244a531412f066b19b31863a84bd4527e6b4b709f96e2e861c5b94a5f98209b13f24614c7f1066385293f29cc936c764b49233662942a64fc2a54131c4f4468a53245f9c225e5a85b8598b70ba6cc488ea3241fc5b94a608b93dc52c9e8528b521a3165497e31c31c4598604d9827b91b1a328c639b67984193f043d3f0a348c62889053294db31c338294539b67b86d9e616a294bf3341171d4c11923341cc468b519a2fc879c20bf304f304f21e2fc234c13dcd30468c32b6a58891ee16e0ea8b8d48652da2e8c90a51861ccc536c56c608a194119254d990f322e5ac6daba669de06496336cc70ce2dc08b324639e616e699532460ea2c45285d1020ea649b67b850c179b63255f0179b62e411a1ec5896e36cc93bceb)
(br 199
(k 8 16 0xc91c2538db0538c11c236a2e1b628cb70528a719a6d88d1c21ee29cc916e86845cce97d322a593d272c28a592316e45d350e11be296332a29a60af94543c7db3228abe8b136c3ac16e4fcdf1a61b4548ea334c90d319a9c8698db037d991540f22ecdb2165299a2d54109b14e0eb0da6f8ea38433aa598534c4f4868a50fa2c4db5a4811a921a2966dcaf98b4f462d7513d13d56ca795329625e4f585302b4900999079a969a9395f44d45284d48d34d9162436c3ccb71c65dc0c92dcb397e2e4608c51673cc2fcb39b63352f0b58b717e59cdb0872ee19ce343c1a62ec2b95f21e7084796917e314db45d1b0ab17614ea184f8ab34c5b83346990e18518b5a4bba964e4a194e2dcf30d3182102294798a93345ba2e18a26c668c10d29823343cc7b943324a91993125a48136cef)
(br 213
(br 200
(k 7 18 0x528b726a3ecdf18e2463dc5b9a621a1641be398a90df12343cc3236152778ea0db48d3516d11a4d43510d1be4d4550235d92a42dd0d1743dc6506f88f0fe6388d1b418e27c5f8bb1b63dcef03a9b63ac45986529921d620c1de368c33258516a04f8a543cdb2163cc7b86d8a545c52c798c383348cc31e346c6e456ca93bccd)
(br 160
(k 8 16 0x6d3ca294c90b38f718e668e106d16e629453165dd9d16a19d31c334588c522e4d84bc8b9362de26cc34341368b86d9122dc6483557409ca2e31cdb0832724346d13d21a5299a6f48116ad4864dd55b41d62ba3698a7f42eacc856d9926d9d35a2ee66426cc30c369445c5b89b5750d16734653ded1e5031c553359d11734a2945b8b14348116aec89e9392da18e3cc6f8f714c3b2654c6a1a7a4d6b0e1b69788d90d05523630cdb10d294e10d2a1a6645498adc826ccd86514a6f8db34a0b71d4529c218e3dc70a7a1f46b60903e8aa0e1664a53d22059d06d2ba2dc16e31dd9434dc98a2d569)
(br 192
(k 8 15 0x30aa59de5d49e830cdf4bc3bc6eca99832ea9a8c9969246a195b0618e343c9a8fb4f4c70feb726f44d5c512f614b6856d0f4f4c484bd3d7a587085a9e5e49c93d5dc29e878bb95b57ca597d59c43c794ddb0a434824dd96d2725a4db0c29823853515b5f42da6d98548d17064a5e2a652cae9e648c3843ccc2aba32425e649dec5852cf30ef325750a58d7a9edc89b08313e624cc9531de528aead26d9ee0a9b0a435691691b6625631673be30a609872ea9a95d1f54e4b7)
(k 9 23 0x3529f93d13f50c7b88b92f16353c774e2aa6878ee90f1bd6a46656d6941c51355d5f56a413f2b6e2b52332b6b4a6b55f0bfa7e54cba860da92ea45d4348c60cbb92f16a6141a8575972ce2d4b798330a41a960d28c5664fa8b537a75426d356a46bd2502d352c2bd21be5bc8789f90f1ee6152308352c30cae8314cd6a5a516a825d91972ce0d57d0ee9a943c60d230e9b52af89aafa7653909eada53c1de46d4f27ac2860cc986f8b32862dd7534a20452c9e92f30d0d1bd61448d356a42a6668588cd17e2ddcb0b722e618bb9de1d64bc7798a9cb720f752c52c5b8c726c1b4d49bd35ac28978a5a863bc8d9bd3265ec9f98526a0eb6b5756e414a628cd10f16e3347d2dad28f695b5f43acb55e44fcee99537269453dad2ea2ee5d4e28529c51eef28e14129e82dcbb8c7664be9c532a928ae9a535a6e57910d0bb10270b0a2964f4b50ef13f28642cc72ee14a0fe4bd3f2a65b98ab48a799d091a6a66da93320a98da434c72ee61c36d171532dd691172b610d33a3151752d7d0df3ea334b397d27a04fd6d186194929b6608b919a0c71d4669c22345b57d03158936c668c348ca911b1ee45cbe861a46d685989f93d2dac486096d27a61a1a05b989186bc8ef179494c11be385356e42fa549350c126a674d695d5e4f48c19792facc8d289fada4f4ceb12f6866821cc519a2e856cc31663a87b8cd18a5883dcfb22e18620d0f30e52ca514b2c65bd7d0184a51a6608e10d356d3508d0c11c28797d1352727d96e4d8698528b704f8f71d45d8b734c22e2dc878ea61856c9fa1e639c222e34cb106db322463dc438ca27a52cdc94a6690214a0b714a5f9c230c384d31d63146682949e9c2978c12d601)
)
)
)
(br 227
(br 200
(k 7 14 0x8b93521a2a452cc337c3e83bc6194a48cc713534c0d30c73adb91364183acdf30c3f8698eb16e8d80f62dceb2ee5486d26a778152758d3166dc8439364686d87f0c28db2ecef0f73ac63863986529922d437c6d86d8b18c948c448ca2d41b4868aa1be61855a3629e50ca98a93bccd)
(br 160
(k 8 16 0xaa2943e8979e938a294cd0a531433aad97706d90264a7a2d413671436d3d3facc8708a51621365bcc34342342e8e10ea0d55d0638671b41a98a3241ee2247793f574de9e95ac1469f87b0ca18e37c5b95f3ac778db021c730ca31cdb13d1064e4b690d35a369bd14a669022d5a908d1c231656c9b3da19a36cae8c935a1d63a63698a18a1ab5219a32864c6f84bcc35bc9fb3214ad295d43432a434468353ca2a8750538c36a46514a408b57642dc9f91b1b62945ac6d92314a13f675991526b4cd0a93325a82c5992fe4345498adc835a709b91d41ec758e10aa9e8434c91943242ab3a1f4324a50c90ae8aa19252b3a1f4b10db18e34c7583246d0f2ce98a2d569)
(br 192
(k 7 18 0x6f49c99935a17d1926281eea583adb957c91a861821554f312869390d28670daa1939664246a194f4d452d5d15d56da901d63a85d36c5292352c36c3fa6a4e5e50fb0eb50c5987ba4656c1fcada72b68b491b0778eb1c63848d8589865292352c1866f8e10e12d5351b9296385396141c23ac6d8608aa1b6ae9893dc1c22d256c609b6a5a2e1ad5a4a98bf2b69789a8574c937c7b8ad96905d304db43d3d)
(br 264
(k 8 17 0x1b466b5a4d4315850dea7e5149c9752ba135514ad95d43c27e314528c34345d55d26ad28ba95b0ef22ebd87992f1b95dc5dc778f35ed9306290d27ad69353aac1875497939294ae8b56154b0bb95b65c27a65d752f65749cafe135754adb066155f1353aa4e4aea46d48ba86195316e878a78758cd4f436d6d14f18ac2b7227a6155f10f29e61454c315856e5230af98b2f6b695330a4f4b50a29435ecbb8a195f2ee56d7516e28a6cc6693d1b6b6b4acc84bcc997532a041a7e1063d8eb3253d1d43cc709b92ea4f455086b32384204eca096946510d2943e8574d688d14a6496218b1a63ac6d975664caa4a1de6548686d23638585030de713f2cd852d44fc758aea4a2961be34d9718e2dd8531569)
(k 9 19 0x19a7c41d6be9f11f1335ad26a614614368a53140da1f49e8ea0e2628b50c99be34c708b54d43846093514a35e618c50c5182baa1a296778628764c5182be8e15742f6cb99b081236a29392ea7541d6ba9a543448c86a6a3265ec56dbd272c289e8c5575f16a45ec5d59b3da5bc376979cf61c50c61a4629e514bb84f4ceb26614bb93f16f28aa7a1e27a3acb69770c289eb26f8aa62da6753f0fb30a3154f61c35e53ceb27e5dcc2abe1d636c648ce8eb1a638c810aa30d236e44fca996d30a4f4b50a794314543cc11662f69f8bdab65dc4bcbb90f2b6ba84d4778b75dc5d55b57da5036cfb352234528b10d399353c77917315450fb4d49cafacc86b45b97d384d28a51723147a45c8e11836b53d06d89f98a2d5991995f52512514a3844345898ace86d8e30c5a5e43c4bcf71e634c6f9253243ac27e62db91b4b10fa2d4628324528a19252b6618c566427e4bd43654d2a1a34a714caaba17631429e20461a5e4f4a59be27e718d311725e4fcb5615f15a40a51c6f8ad21e630cfb0c348c56ca79a634a57c2ba6955f2d29e89e96954c5a54f15f0a52fd3f38414f804589531f14f4e11a65a853c549e626a618b716913d27e528d493d1d4db09a90b4f4d330457c7d856c5495d36d390db2169f8d331589)
)
)
)
)
(br 241
(br 3
(k 9 19 0x59cbb94f3167b82de43a464d51711214e45c7b8890a5889102295770c956c31d3f334ef046a2e21cb48ad8a527e5f8c71f634c56cc2846a7e13e1e6778c3294c90fa19215b21118645d4b61430d0d2941063245b9e650cb1a7e6282ad0f2c652c8b858ca1a1618e294f31669f99a6f82ea294369ee14a5f81de1ac2c88111e438ea638ba96e16e629920a512f296778b717e64986030c5b8ea6498e3cc53813e30d5f1f611c5b992cb9be75828c368270fe23cc71de3dc538918b30f63bc59cad9864385987b9d69788d8bb29416e0ba1fc3aa2e9193f1a705d0ea638b719221c4d9d60911b45d8c4a1a5298a1f4135184b485f1763e86d16b19b03d2b68797d246548ec9792b648d3529657445c778663a848cbe8a9a969a90d10e5284383f88f1d4c930454ca7835ac65f4a5831d0f1533dc53cbf9bb1668ba460a51849e887afe18e9194b2f29f99a6d88785f8c118e528b70638f71de6086f8f714a48ccd3cc0873050f1de618bf95b1de53c21c3bc878ba608b127e6d9c60ea1944d81ec7519a6d84b16a16a5b8b1a6a0da1b6324668b74344f458b0a0db12223c4194a9a8aa2965ec56c9fb4a6342b687866a969c82cead95326a5150f1a65f5990ec9f7434ce99930ab48e590f296515f12042865159928219a28c638da145664810a1941664c09792a43243c8438b32f25a86d6151b16b1022ec6486493d2d25e4d48ea1b43e86d8c915b0a62a99aae8b394b2de2ccb4808f31c751766486f8fb5ac6d8a71412dd2f0b716a4d51721e618574afa7e372a9838cbf53c7c4ea98552c52cb495f4f456c9e95d29e52d81624e1)
(k 9 17 0xb784f93545c25ed997d0b73725a4be94b3cc30d0f05d9664fcfb1a67088797d11752c1766386096e2de65c51a5e25e18e2dcc11628bad20d308658d0f2962ec5fc2ecc145d2305fca7a1e21ea5a2e59c978bb06b0b39176648118663ab616e59c112409890d646cc70b1b1251a7e6d8638b30c918e2cd8511222e3cc6dab62c69f81f46296e30a56ca7ace2d2614ad93545d5d0a91cb316b38b398e2b62dc44a2e358294bf18e2965c8d315b2964fcc562414b2723158529457c8b84d46da2e26d4b56c43cb330cdf16928a0a2ace858b30e11824397743c46cb717918e2dc2fc60aee9f8a593f0f314a30ccd37ce30c90db04191e2fc3f98e11d2f0c312f2dcdf0af97e48d3f15f25e32428a6f93f2dc6db4e236624408c90b71469f8df25ecb85b8f318648c6705b9234fc3852f5dceb0669c238c58c7592336c27a2d6d498132421cec9821b637c7d17233a3041e69f9231949299aae852917086ac62cc438d48ea6d8d4854db3296f8a01156674e1172645893dc34c618668c31d663875aee30a4fc558751a6334f70eb1c64fcb70e329634cf314b14b4fc2dceb2b66d8a599334e36c2f661ab62966097745cef)
)
(k 9 19 0x1a63bc32453d670921f4294cd37c3846487519a3bcab0d32464885b90f18631c31c669be18230cd30c919a778708d318e48c619d61be4fcbb8918648f32163847187f29430ca799a638638979772ac918d49533122cc639e67b8334b18c31a6708ef0a50d358cdf45c6d0b19ee31c31c669be21e224609a619a778eb17705f8a31bc2885d31c31c918f30c67b8da15b6e0b38873666f98648c22e2dc7b1d612f2949f94127a639c20eb5f49a8b711248cd30618fb1a6708eb2d43ac9193f0df1a6438a50ef18646c7098e648cc90d1921c69f9233355f0b306d2fc4f8eb0e1324858f319a0c31c634ce119a3250f0a283e8a53846496e334df0c10eb324ef06087d19aae86985998248d890a993e2ac5b9de7bb162965040b93167798929422ea590f56c1d43ead26f87b8ef10f1821d4c338d751b935208716f2fa6953518420cbb29454c518f727a13e5ad5d0da3a81ec318318b70f6529761ac2d234c598eb30c7538434a194302d7a4a34a43d3d1d40d43a9c25483dc752c421c25e9e90d06f986438ea31c5d99227a21e28252c9ea2e59c4e4c756c58cb79872fe28d3f08b8875fd23334db08785196e2ec176ad92345c53c528872362c4c736c46c36d1721e22e779a628231c6481dea594f6148694a4fcdf036cb11de6f85d87f2dcbb8c93acc5)
)
)
)
)
)
(br 102
(k 9 18 0x46c1b4bd8c737c7bb3212aae86f86fa863fc6985991b11e0f896d1b5991526f8f743c638cc92f1bebda720af99337c38c6fa86cc8bdaba2a57510f06faf643c4b16b0aeb52564c08ca6483246d294c10ae8973dcad848ca189b18a9f91b29634c5b4635431a652cf736c30c528f49921929f87f85d08a31c649521b456481069a864bc9f98729e3722a68797b52d991cd0ba3255d3bc3143dc8d96a1ee3cd7b0cf10e53c21c6da7e08731e42d671ee27e538f62b254c9793f14a3385f81b4db56c5291e878bd8c38a794b37a755f143cbc99221e69852d008bba867146e56d31acc9791991fe0b327e325997c5ad2ba09cb72714ecb3308ae63aa5750885288f6055f384386cb8ef2f646c7b833c6d1022ce31e61d9956c1752c65b4c3b72cca7a27a3255d18715b2ce62d992da35e62d592f2a9854b224bc152cb8f8981322b38a752ca7a1e18e57487abe6fa4a12534ca18c70d30d319e518989175ec9f8c73cc2ba4082a55d1746284b94a2f63dcaf8a7a1e9285ec54ab654c9e94318aba85f4dc8da19e15225c3699218a52a1e609be28252c5181922a8ba2544095215327a60943162699c608115429650c9f8cf66425e4fd0f14ac08a18813fd253850d)
(br 90
(k 6 13 0x3d29e14358c5ac678f310f30d3d28a12aa59c619e7592515f19e0cf29ea58c71b417d6b4c2855186c08c2b127553d09e8c703dd4b1febe93d33cada4a50d3528a70823645cf328a6987f83d384c5)
(br 98
(br 134
(k 8 19 0x16729614329e518a524633c698a194b30422e69850ca0ade5d4d298e799b607d98931ca587354f2865045053f0cc8f34954b7544c444c7fb126756904b90606f25c538e60683d0c12d6262304db09724a6489f99e2dd5d1742625f4c2969352674a50ea0f4674d48755747919d694d687f94b0518b92d2a5ab61b6608c995f33c98aea6f83124c46194e2625049f98e28252c971b40ff1be43cdb16e33c5d1541e64fc679820db186a5a4a6255d14b16e30c50cb12a608736d0f19e4c5753ac2ba1b45286795d286ce8e21621c58906d3323aadc8a1b123326255d494e1)
(k 9 17 0x619be05737c779460ea2ce5192e1de2f2804df1e6ea8674c29be27270af66054b14b0b16254f09894f33a385690db19e5fc1b631ceb262ba845cb7aea5fdbd6a456c8b856cb997746cb386fad66e59d05f96737cc10baa2e9cb321c236c7d8cc97f1671f6665752726f9310d3305355141676a4608c4a9e518c4af64e40a78ba798c48f318634c34ccf2626f94619d2626f8ef43dcd0df2b65f4e119d3246a4b486796746c70846c5d3249a836ad61d628cb708792e0a31528986d282678fb1de1b63bceb1c29c814b36cc18ba7782de3ecdb17e19ea58ba6f86d8b73ac2162e8eb144c15155d0779ad2ce4bd4b29e60412e29cdb0ef1be56cc307597b52c9c8878678873ac36c5196e0cf52c878eb605cd0db19e05386790e6db2e5dd4b5a45d1810b1a1e605cd2f21bd33a4fc5b9be1971b4d35a4b11c20df19ed68d6b325a4c9575250c09892a46499917d13e37a4bc9fb5a369ed09894324a56cdf1c23320c118554d0f246de89197350d6f06d1c29ca6a154d283edb90b7b721776e5f128236843c77ab60ba75a721b60fb36c9a99d3e26b436da933210e25c559a62e851305455b41811b9755ad12a3681675f54b16e6f8459c23ac4fc950be98933aa58b73bc48d5319935a6043cdf153c9caba17d2150e62e89f8eb6b46d0699d63849504fcdf2d2b58b70c93ad5d06f8da04599e6f8ba34c3bcae8b73ac764ae8d32553911b1de3ac2ce52ccf0ef2dd5d12a60a8a03d45c514649833bc878bb028abe99d59c186a5a2e28a1fc9f33c17b3cd4b1de16e5f9820799454228b89f1dea595f56cdf4d48d)
)
(k 9 19 0x14b4d45646d30abe83683693537c7b8eb4f41696755927a6344a91a14b0bf18e36afa06d564ea89523417edc8c73129e9c221e2ec6396227a5c819937d351c21e8ea91a64831c2984b8871ec21e5d8872dcdb0b734c33c5b8870cf2867589a93d13d2963dd430b70da3dc3fd4b3cce30f716e2cc8b83685526a4f58910f11616e5986d30c0249eaba6f91a2627b414133cdf154154598371a633c38c6f86fabe438b73042ba6fa4a0873dc49431c5d89720d10e7b8ff50c43d350c157cdb13f29e0ff25c399cb186a186386b10e3fc619e67192a6484bca18da0ff1fc2e86f97b20c5bc50d697b4d2b3a06397b754df49452c30cdf1691066d8a593d1b94c4929c56045cceb16f1f558ca58af85d93136c758c485512a5bc1fc6f9851c6988da12b00ad20e68da3adb91b9664e2b02f6854c0aac4ad2989350fb1890aa6056950c25eb4af61d637c9787589895f17e624df1b53f75410f2966d8e214b36c610670db18428838d0f2962aa7a28657c50cc0a962be754a58afb0e20c2ecb736c956941ee9889a8f724a4bc79a9e0ff31c978f750c57d3f0db3ad8d304a50db14a588ba88d14a09fbaa0db3ec9198e1b91556907654319e30c798c215410c956942863dcfb63436c9e94b3aca50368912d26f8494cf1be7591a609720f889e8c3624551243a8eca1107a57430cbb8da92810e3984f31c69875419c638dacc89faba63434d890638bb8dae6b029292a2d2176928e29251e6b98929021b643c43c6d624a53850d)
)
)
)
)
)
)
(br 17
(br 66
(br 123
(br 110
(br 109
(k 8 18 0x16f054b12385534e42c25ba7e58cae94f0a952c564b79632a652c70a5e14f2dc649aa08112e21ccd12f0a514225cb999a5984190d2dc6a8438830992cc6a8cd15653cd30c297121a204a514f16e508ab13d07676c9f2ec27c5589b0c92cc504a796e549fa31235a0b72ecc490217425c2cc9f0972acc90d316e434993f4490d31c23540ab25c4f992264548d31aa7e8da09f2ec4d81a64b89b58cb70bb12e6487e8d316e27c218bb2cceb1730a1ae6564a78fb6941569f98558cc39db13f6042b2694bfb3a0be5fc5cd6318b1665da5e61c55a7218710c558c293f29e7e85d8c93555d28c27e50cb71a63841f6a19670b3a7eb998f2fe2864fcd2ae213633d918341910ba649fa34c609431b4664558d15b545)
(br 76
(k 7 15 0x136184528a28b53045ccae81564b97352ca795d3f41462ac48c5589f2ccfd02c2d297b184b3156979025b417c4b8a3152a18b988105f9fa50c6d13f28ab6ad664853c870966981464d97e29421c28cbf15638cb5143324d50ab0504a30ce5988b2dc2da519890fe4d84e46f9462d4a916f29e14653c9b34ccf)
(br 197
(k 7 15 0x5b4d99812ba6950f1d605d14a9c8df0c93f4b0a7a33258c3ad394bc2c666cc39734e461cc4abaa9813e388c92726a863ce1366324918ab3f42ac59817ce133d2f0ff19e6fa962a698837d7f0fd1bea5826c70a9628d2f53c0952722944096e645a50da1391b4e10b89a90da97af613d33a5c4c89927e825c7d973664b8991262b6a8a2de4bc2c63fcb796e34d7316f13638c228c948c3fc30a9e5fd43)
(k 9 21 0x608d11aa33c1662acc914618227d8910254826cd534c34c5f93919a324e102043187b13e2acb309f3ac27cbf3248b8d53f438c6f8c912ea18b78b18fd17e7081632dc5db8e32a5fade6a8c919e1aa33c649be0a34e46f9431927f8695391823f45bcd52c68781b44a8869461565857316d3125bc37d434c45dcb788ee3a5e16e3fc678c90c928a9895d53c29414a14f3ec711165b89b13e28c558d310d2fc2948b94137cd50a331250cff011d6329e5b89f17e7082dd432a653ca28b98972bac29920144a5344b71920c930a34ad6ae6574e11a667bc60b0aee5ec384918ff5bc30a648e161dc70ff19e384608c959c3fc89961156a789897e1663ac698cf07f8ab5cc5cd2f22e15634c5b961286bb86f8249662ad6f6bc58c50c6fb2a3ec67bee0c927e5b8d31be3fc59ace25e16f2dc6092e5754f1612625fbc7079060e30e633c2dcbb1a668816e5d8d319e409421c72ce16e21c678e26894616e21c5a8d319e14c5d95205a98f38c584eb0b5992694a319a5b817c6696e48c439172ec950508a31ac868bd8a3254ab0709aa21a7e939066a1a4c58f08a37cbf12f0bf58ca78624a51d628cff0bf19a304ab05b8ab19a9c94315322e7e92f0fd30a28c55aba7082c83444596e2ec5f94a2ac6085148786730a5b92a6a84b8a1ae64c4bd9450b692e5cd852ba6485085b92f324668a5028c8794a354b762428c7d8ab2ba284e11a66790602a451ad64bcb0ada0870f64bc458a312f2a64b9663ac5f9fa50cc90c145c698648b51d634ca192f38414632459a5e1f66f8d333c2ac1567096a304d51b41023ecb717e0811765b85f8ab0bf2ec409c20b7384228811be679521a50f21c4708872dc3ecab3546683a843897354c1105b7)
)
)
)
(br 134
(k 8 15 0x14b2864fcf305b8b193f2ba7e85baf67d84d8519b158c33a26d3f1627e84bcb5ac6bd8bd8fd1a62fcb8ade1fa5ed5d5040d89fa5cd91282c282e47d9fabb85faf618f1c67e89b4fd4b0d316e33c5282ac5b9221e45297e879aa1fa37c6990f1aa0d543ccf069af643c79a622822dcdb8d521e38d3f33452c7d97b1d610f2e626c7d9aa21e34c51694184f293d19a17328658ceb17324453c97a1e2e86d9325098230e66450ca59620b725e878d36942e66e4b118216227ca9194d1)
(k 9 22 0xa18f3087ade4e4c885a843de15dc9f84590f2e2988c897106d4c4bbae613143cb98db174a0a8a6a843cd31711bebd8e133214565c9a8a293f5ac5197b1d52f6c29920c9514878c16955d0fb0d350cac94f494528688fb0f22e4dc85b8bf1a625e6782ea6899219e699413cc3048b8f316e7196a9e8a090f01e8f32962ac6cd3f2a41b51713e5f82fca134c50cbb8d327e06b1de06b1ccdb2ac37c778f32dc27c6997725e10227cc18630f65d89793d2e64fca096e758c88ca95d30a5dc9f8be21c970ae95329650cdb10f34d230db04fbda5d85d956529421d61560e25493506d57406d0e254a7e2ec91ad6508fa27e0ab2947585b8a51d69f923284830a989927e5b8a994b4bc1d69793f1460f64382ed4b28a4fc9f0d795d14658d850974fc9191e6d8c296b14123c559e61d66996627e22c4f95d04c96e52c1ccb311627c27c3f963296919d63bc4fc7994b37cbf32427c13ec387f2fc9f8c92d406f25e4fc2dc4796625e45992758649de0528c952d8514b1e69f8b337c7197214a2c4194b913925e5c4ce82ed2f15654c9cb0a5eca295d05fb1626d230e313653d3f22c674a29712ba1b420c698ab16a4d8624591564d49c94b28a5f93e27e26c649b66a9fa24650c5acb09872ea5bcb192f0811a229477a962fea7a1e0b952ca1af628643ca58d319e1ab4fc2fccf384b51e91822042d43257b0b54fc60b320f32d4d14f42d69e819d33ce14950f574162879aa1023240c20fe5bc479252e45c55352cb981844096626c508d35046ec64a86918505991535c4a50778d51c2368410b31de418558368b3284528b736d3f3f4cd)
)
)
(br 91
(br 110
(br 103
(k 8 15 0x1f6b19be1522c64b97634cc08688a94e44bc4b8bb4fc5647d93f09793f3445988b37c37c4099a10246ce50a78df284d35a4264b884c82484f0ba21ca120444c1c622d3f6cc53c9e9565c4a9071a7e6896a0ff2dab191b27257425e34c8d8df53cae95912f2ee9e8dbaa616317e53db71fe46d3f5a44fc6dae65181fc36c59a5e2a5391692c62c68d8519532364e4b1a5e9e8b7b3a5c42a48d8d99633847fa7e8786a92f07117636c69aba2ce644174c599d3b28d84c85d4e44695218b4f4899731c20d63ecb98e14bc69489a7210f37d6d1b66887f97f20545)
(br 113
(k 7 16 0x13215ca91a214f28ac3a162ce6a8565b75a415227cc930aaf829e6cc52b6e858eb1c20858b36ac9948cb4875a051322b8518eb2ee29e3ad2378c28cc39232c66d86cd6734a63c6f84b35e17c17e649d658d5f4fc1631a66bcbf8df50c57d3d5a49c86989c94358c2d2a193d46cb516927261cafaf606894f2358b0bb36c07f37c5d98b5ac9c91b1b6c3a8a8b83254316b272b183444137c25c60a7e1462469f8eb17e2b89f89f8df3444e4bf57cff)
(br 127
(k 8 14 0x10662daf29e8787089f15928c50ce53140fe22d1b0254548be8d8c521e26c4394664853c85b1650c434c53041cc598a304f8a3324334ae86b3448307f146624b089790f53ca085590b146a1b161f628c5710d14609e728b33143355f37c1068d96302f2b25985acb38c3ac63594609b32428d8f2de2b89796142cbf0a90bf0c3ac65cca18d6063324598fec580bf60db70fe648ae09f9462e64bc4ba864a8b19ca0fe5998a0e62fd5f09fab22fc9c96348ceb)
(k 9 21 0x18a7283592f2be54cfd29e15d1b02f8504a788317d1b28645c359134bcbb0fd17610e53d1b2469f81aa438d39369f96f2c657c63c59aa60d642c3896316630450a7a176a7a1e08921615cbf09f8be44cbb0871664b8c15140be4fc8797627e2ba354408b343d0b28c5041a2a293143c8d857c898b32ba58c728a9504305590a11a22a54507f306a982ac5d9835a43f94550d170688a944c0be54a366488795d0993941065757127c53cc390f3448342b8ab21e54a166f8b389918b0fd58cb590b2fc4f8504fd0871c227c7f176af87e9451321fcaf8ac94513928a63ce162cb1ade050a7a514fd0d7a8a44ce107310e5fa1e0e63340bc5842e88d1423f87ea162f9131312fd4f0608a117c878730a919a41808ea094f1cc990ae19a2343988317eaf8d537cd315f1c25845bcaf9a54e40ae564508790a26288102f8331460bc2385da265089713616953cbd93d2be54ca192a6482ec3f9924f8e54bc3060bbabe15c62b0627a57d731ccf180a58328c2585f8c66486295f1731431166295f325634fc0c52fc4aa7e9181f45f21e26c03b2262052f27e3589f976b19b62de1776fc9f8fe5982f82b8bf2a4df3ac1935dc3f9b31364e420c85977136b783444a881515872ec0d29464aa8a57c9c93d2a60fe418b31ca8d8a18a3166394eb0c3a5e36c166c58b79b6ac825ed79b962c5185495d5fc2babf9b62feac8d28fd644b6a8a2164bcb69914c42ecb7869897a16325af05e9ea1e07e9465acb0b0636cac81364c4c93ac28d1b4bd4f0628a53944f83595d3442aca90891820742bea18979672dea29a26a8ac96b1a261410628c3b2a4c937cfb)
)
)
)
(br 102
(k 9 20 0x3bc79a362ec224559be1562ec7fabe34c27e72a460db9a236cf31fe3bc2cc2483bc859361125297e3244f9be1fe1666f8ce0679e61b677b560aeade50c64b266f96325c4587f8e119233c1b31fe9e9927797622e4f4a185f8b337cd35a4052a7e50d693447f8cf0679a67282cc45c8597eb482250d1ca2c5411926f8a08c93847f1630df53c61cb1a7e1be0c52c4e512a1664fc3cc951de394bf097205410ae94f102394a097e46825cb92ac37cc90b90f31b68b8a08d153cd328c3fc858b113d0b32c4cf13d05ad5d14aa095f2b254c6094f4342cc3d93114a2c4e507f90b1829e9a26f8183435412cc7285911e254d5014a67966448c50a5344608792a653c27e174c50b22944a861102729b605599e295412720ab36c288cf1462fd3f192708c589f89b13111e52b0e26220c952e229e254c13bd0f06754111721636c778f32c69e9535a427ab785bcb38db2d6ae9be3cc979532cc9c853c2fd0b19257cdf0b88c51665750f0c52ac409b63bd3f0224589392a645cb30b312e2ecc536d233f43444a8e11fa354b5)
(br 134
(k 9 21 0x33cc7a2e0c1a5e7d832e7da5e44d4f22e31e6981433ed2f1413fd4f3062861a23953d0975055f2a6d59be07f8e15a4fb22e48c6d850ca994f2b22fd6937c45c674688e51aa2e4b8895182b49a60c134c918f3244504a993d33a4bcfd5bc14163c5f8c13fcbc8b30a0b3a2e417e62ae2304df3ac504cb844c3453d57cb996b29e54d690a9a5e495d50674a7a626d42e26a8e15bd4126a0625693455f4f5a50b79534f4a08898df1462c4ac97953d9343c3267d8b696936a5cd4118229e3cd3110f4d40d31c6728bb9a2af8c14f45a55361c64c5f87586b54f5a46295f21e988a98d69a53228795f4d4b09590eb2b29e88b8798c51a636cfb2be48d4360426243d2f1d65fcb081fe5dcfb4bcb99172ce48c69a8622eac935034aaf9725bc564d11828ba7abd88797b1d60d11823946aa1e45c57d2f2d2a995907586f85ecdf4bcafad27d917246a1aea22e1522c4e5057d693326f9a216934cb39822e2664d489e86a9835fcd3abe5cc1be89ad63cc7f8bb82e4df6a567504395591313ea5a55329eae8384a097e29e2cc509d6057282799be2ac104e30df19e5055f1673fc0971766a8c11a2264e30c53cc33ceb48c1c228c4199e57c7e8585791822cceb43d3f)
(br 158
(k 8 17 0x10f1520758358e30aeb494136c7f97e2ec2c44d8bf282122558991526788d8b312a42c20c5f9be0df12e33cbf45c25c598eb2e4d303bc588a26f84aac2059a1e288df2be5f89700b4ac95f2944aad27d8d3344e507d969784c11920488b136c7197e34c27e18d5f3162ba2a4df0eb1f61064d88f3bc798b31a6648758ab2e646c858f31de38c7282cd171e63acd32e4fd0db99228c1a2b988934c14ab18a319e2be2653f17e45c69825517304e30a994325e57c2b2978a19fe57c4f93633c9f88f15f27e33c609c6649d63f4b5)
(br 126
(k 9 23 0x39443c708e51c66a8508b918a3cc598d532419242c3ac6f8e32cc458648e12a437ce54fc3846f93f43c5cc418f31c6394ef22e2d25fcc798317f61c8785b571152395410fea783846aa7e45c77a7230e1fd3519d1d62d23ac9f9c21de4fcb91aa2e217254ada13637c6a98aa281923553f67433243d3f0c51aab4a8a1fc4fc508a293f3245a8e317254bca5f830e72a825142fcb786296d30e1be3557115f675412a64e41be648b317238c6a8c52d2a2b0617e205e52c434c1d65a54f0c930a5a55f37c1c63ac38cb30eb22c1ac858e3246548719ca5fa7edd8bb83e9ca3cc758b79be3bc21e3bc591622e645c778b92a5450bba8a57d3502fcaf9d61d615cef3247186acbf8a32a44f9c239437cd54fd911870a086a614b11022441649909f9412fca90352ac3e8afb3a2823ac394529851d62f20ae1aca14fc7197e1d6699c20e31f4c289a91226a674a296208f504c29226a83a8391aa2444fc991d91b75043c83c8b15a55d0991425a59906a9f54fd850588ab0b23c8995c41d4518b11221b35049933a2ace504cb3a35aa2bca1d62cc1aa264bf15648d3f22edd98a6d842cd5192614384b995f2462cc5a8b91ca354718af86aa46284db4fc48cc28c5aa65151759c0a3164598df324858649aa2e21aa1d448899059132b898a2c4db09f0bf36ce10db0c506f97e1f45a4d498ab1a8254c17eb48d78c558d4f39429e1cc599531324fca095f3ac6d8e52052f)
(k 9 17 0xb31de0b13bc4fcf334416f60d4527244cac95f4d4b880970c2144d116627c2a91b37c2ca8a6a810621e688c55644c8718cf1fe48d5f4fc9a8314fb1d637c69a867286081f697a864d49c98a272aca4a0f33ac9c8509be30435a2489933c166344df0b23ac65cef2340bb2341d2be61427c5989f9a2282da84fb0a0f4df12a062ad2344df1c61e4db1c26a86748d046b0e304674d4999514ac86a8f32b26498a25535091a7e54c6b459cd68c521ed49991d6a084e4d11aa2ac13f5e43ad392622ad832b26282d2ac9674fd9d234e519929e6a4b883ad3f784235691b65d4ac95327292aba0eb1e637d9d1824e428ab48708989be8789f8fb48c2626f8c1324385413545d4798649aa9a83c843cc4a7eb48b49672626a54139427e64a4a2847d0d11821a2304e31251827586488b13e164689c22de5e4c095933236c1e646923344b88879732be12553d632865ec9c9594d4a098a2e643c718e107590f0a19393ac708db5cd352e20df2e63cc8d1926898a50545010f25c89b7a2fcc88c934411a8795f4d4df15f38c2ace13556d)
)
)
)
)
)
(br 139
(br 110
(k 8 15 0x17e0fd2fcd33842ec5289b3545581455745a9c64c4d50e33845293e16a2ec6992e05481bc9788656c973f4b30e32ac6080762b2bf96b29e43a1e5d848c3d98b11b12e434a50793546282cc971a64c9fa21e07a514a91a626c688c512a708514a7952384e32fcdb05ace114f38c2a44c8b31566d8a546c29643cbb18a13e5a8e54bc0bb1165289f384d533c3343782ec9b087286378a29435acd5066ad254ca094b33c3446790b294176344598c533c4c89714aac9be0830a936c558b32fc18c6246d966678628d137c2ac5f8e310f0ea514db304ff)
(br 126
(k 8 17 0x59c5dcb325c2786729e1cd4b2f646c2641b5230bf18a2249f0b7a9650c378b38bf4d49734c14b272514a52d64d4bb89a9a65f9c22ec1933ea5c8d51766745589b25c5ac708d52fce5010d6f17621cb30b324610e11c5bca592f2cc9731421e628a51520ce5993605d97910e66942176598368bb12e2ccc523c0e52ec2ba965749e844897176179394b1058cb9a1e528d3136708a15a42acb894f48cbf36c2c65a58909b18925e2f2a5ac60e11762fc72850a8ac38835a42847096927ac29b610e18f5a4628628b956d631bc02c5c74f487aba4bcad953286b4ad616657c36c50ab69a8598a119a2e433497294df0f309a8812e4d315b3345dcc296b3145a44d8c536cef)
(k 9 21 0x15b36cb595934a0a594537d6924638c708ce9535ac3c9a53541a26f87f9595747981fe518bf6745d9c22b6575410919e63846f85ad9d514d52342d64e4798ba3846a8b88688c16747842085d1942fc2f2a59432be6f837d9d3bcc52353514a11b2d66242165e4832a66a99d5a462833cad931314548d5048d7b1a6176015690ab43d4b0d118aa1b3a469ca1aa1ca3cd2321e3843954104d90b1c26aad22847d0d32be43c4d46e4d698a2a419d7848d344b899106d9aa2047fa82a2ada10f36c5190b2f65ac7082a8688a56940bb344558bf30ece86d85c9aa2fc7092a1f5690294e11620e82ac699624c4689233144091a2b64c44c4c899d5a44c4cea1e3c84a8c5504e52da668286504b48a99435acac9a6588ff0bf14b17e1ecb92b66d86993227237c9799733c50434c792a43bc7196916d2be50cff0ce92f1ca56d0f2f617e34ca1ad2ac85a4d35ac56c61c77881286b485c9a51e64bca18ea6d99a21e2ce43cbd97e0df284b484d9ca224cd05f9b65c94a25e4e430e2cd6934c3bcbf2b617e0df5a4d3394d10469a652c674a121e2b2688953041443c90f17e9aa7a05f9aa6992f087a7a5045295926a12f2b664d632de1a225d4b14a29625c69a8654cb58764a1a969a9aa6f8334334688c552caf862a826f9fe17e67456c678714bc25d430b7ad2694ad95926a57c09756d7536a5a4ae96152c58458d6d1a6a0852d6950cdf36c17e284ae9be0d52ec5fac2624a994f26a5ac3145d858cbb2fc17e625692a6294df05f97338aa09592a667a5e18a34d4338454c9a9752c237c574ad9692f6584afa7a0709a6b4a86718b48609851660aa2d2359be1cc1c2c094f1661665f94625d4b0b49896fc5a4df35e0df17ea5b1e53cd302e4a79a638459ad21a6bdade79a1a16f3cc19138d45354628644a0a8a708cd16f09f34ca084e48da1e57ce34f4b5)
)
)
(br 75
(br 127
(br 187
(k 6 15 0x4f42d427a5a90d4d4afa4a4bca1852cbaa1a2d4c1050c6795f4f4b532450c9293519e434c511b18231430475a8657cdd06798a4d4a19ca182192628228a30e2729de2863bcf3)
(br 203
(k 7 16 0xef0db05991a43437c870aa5898a2542c4a114a1ca33cb907d90d1b6234b10468b137c729391e6598a197248cd10979754343e879a466081f44bc6f8cf2347798a648598679d638cb50df1e60c938ca0a860219c65591b57c6d8504df0368df5043a9b6628518e33bccd)
(br 219
(k 7 13 0x176af91e24a46c50c719b61c633ca30e32ed4f05aade28cb19450b9941314af9433ac3ad395fc2622623ad352be468588c919a6297e04398a7d9412be7788686e8fe1ba5a8eb0dd51437cc194b0588a11d4439b62ec5586f925324c513f29e504a58558e3394a29de2364e491abe0c136c728df4d587)
(k 9 19 0xa11ba528ab24a2341564686e99219a48c53cb0b061fc5db664944bc9f94b1bac498a0649d63666f98a13f28a629b662d6d09f94f49438c628ab3944bd453bc272a59234d446c928bf1de5fd5f0bf0eb12f1be878bf43414b43d0d30464895028c4f9626f8c917e2ec67856c58a1a6941c95d1921f4db12f2ba1464687d3bcc50b31431de5187195f43ccd05f8cf18a7589c8a31e650c9a8c138c163272af96d38ccd2d41662945a8c119e4d83164c4bf182b68a52343044686f99233cc52be50cdd69c2946e88d0951a21b6728558bb1b6d998924a62836ce1a9e2d44f4eb0dd27aa2ada19a39453ce9b1e494ef079a9648d3506f939236e79d31812c674cd9b1eaf8648b918219e1662fc5d8cf13e3bc8d0fa628758e32d41beaf8db2863147799a16628c528b50fe38c37ccf375a77dc28ca282cc469ba435a706f8599b6d3b6613631486815cbf2362ac679ba16324a629b617f2cc519beb68314eb1be1f6798e52469a87d8c928252c798628cd34e519de11b2eab192324a37d5f286f386fa1f1c62c2a785f0a32fcbf8629b13bc494b094b14b1465a4df1824e58914f0f23ec1c6a798b2fe6f86f9823169cb8a1561b65d9b30a36ac28c359de9781f4c1057d6d35e5a89298a434a19d633436c5185a8a32cc75836ceb56c679ba1b620c10c9a93f2cc519be27e27236d5f14b2729a8518db50ce3028c8d0da6293d19a77b4eeb89a85156d0f34d4c48a29deb7875a8656c584609250759b6a1a9e0c298a8d8ad9be43c282598f3286b7afe35a5bca586f8ef3145bcdb4fc38c9c91b10650d5f0e51ba20c314b319a1c631456c9f9452ccdf06da3660c7794616a27e51a721752363f8b53043ac5aa4a2e628c9f93962421aa593f282514f361dc7)
)
)
)
(br 121
(k 7 13 0x1a76cca9a9643863c67a9661d8b0db5048985bc75ada0cd2cc5086f14a2e46486a8c91d627c5a4759b65f9fa2de1727596750d2f0688354fd0fe5f90e1464d87eaee06896a3548689b5b4cf4fc0ab13618cc909eaee6989f9b638cfd1a22de0fd2e4589921c65299a304ef)
(br 106
(k 8 18 0x21c4f869d8b07121c2444398a16d2be0c90f24394f59d532d206d21a5981d1a21948d38c36c6297e0ae8791126d9fa57cbb9ba1663345f9ca8784d8c505fcfd0c5162518c136c558b68fd1cabba1e7d8d30b509195f2341622d50f4d4699c621e7299e0fd052c9c95f28254cfd62cb1a1e6d8e50fb33d2f0418d12da50d2f052cb1b2e21aa633cbf8a99455bc1b64bd8306d8c6b78cf0832da3124d4d1052cb314660d8b4bc558cf65d0f0db4fc56c1786b064d4527e7e9434bc21e20cfb1a667ace57c296878878a2ace2cea59972d2a99830891a22ad5f38c14a678b6a5e2ac6d8558db2cc43ce546cdf)
(br 103
(br 179
(k 5 8 0x1824bc6d9351a64944346488999a374df0df25e2ece5)
(br 187
(k 6 12 0x4bcb69451f65a8494608fb43d350eb4344bc3e90d3146981c6469923043244e4baa6a629de0a09de9c8c990f3665652f21a7287d87d98a34cdd)
(br 219
(k 6 11 0x15f1be27e4bc5f8db3ec36c21ce316d1466fa1e1950de5646d98a2be5290d3ac2ea2349798a4f4669de19b14624a758afb662e6c59de0a532256475a4aa78759411f66f8314eb3668783eca5aa629643ca34bd97)
(k 9 20 0x77a7a3ac6ccc795926a1449284589f11b25e7791a1923e98a0c537c718db1562c44f4c12ea0fb37d2f43421c6990d0629b622c869be3bccd0eb25e3344bd3d2d40da234869620712c44c8ab314e50c51b60899595b4324ac8a35746d87d31428ccd0b94346e9be0b6aa665cae93929632eafa1e26a4954f27e7184f49796a1be4bc9287d0b125e4583e9b6628588b9434eb06487d11a4bcc527a334ef69c1b68d8869d62ac5b49c8eb0c12727189e89b0c537c66ca30db23638cc108333a5743ad3d4949cb2e22620c71889b2ed78b78e32fd0f028c89b2e6f8b692527a758e54bc294519a728a18a394eb10e1cad99de1ca136778df34e28c7186f92f11eb1a7f0381a265d0f1465a475a7a2b2272b69350a24941923ec4d88b37c4f8979de468648fa6288988313d3bc1dea993938ccd0a7a4a4d44bc4d53d3acb507794111a58820cb11322acc53943347d8bb18a37cdd7dc34c24a53caf85156d4bcc513d2be5290d3ac19226454cafaba0b922c3ec9f234c505198a3050d0aea7a434cd37c2ec6f95f3741253245d5353149e89e99a7783351b1411de2ad2f0cd4e4e579c3ac6d8a31c628a52d4f2de1f639471a7e3bc58d390b88e31d644cdf2fe2e256cce8eb2da8d878ceb2c69cabe236d9828a8da9e4e444c71a1e1469fb360871f63ad251ca91852c4d98b28cd98504c52be395130ef1cab9a5e1ba2d469814a2c50f58c898d304d8833149111328cdf011e469a25a8469250fa1624bc8b0830fa6d98a24a869d60b1abe52d0f14b53c9f9c60c90fa234978a33149e8cd3bda775c3744f47d8db1d631434c669de18a72a360eb13631472a1e3bca794658432e8793f1a73bc7d8324a794a75a4a0d127e53c6d9c619a7798221e2b253cbf887ab608eb793f63c0d6588b91564fd5f37dc7)
)
)
)
(k 9 18 0x17757c9f15665cb6a4a46c7582d227d5f34c296929760b90e223c4d9fa38cab3bc3bd3f0c514634c7783bc718d12c46093e05cabe7e8cd13e374ab37c5f82263d97e058a264f8ab1361ba689be236314668688cd1065d8ab3bd2f07e9d63ec89831469ad2514166264c517e2c4528629a2304fb0a519a5151b0bf26a26c5a42c55f282628d13acdf14f0e51fa18a5f9f60ae5189f1b338d3f05c4d99fa6e9351352bac293f0d119a314588c10dd3ad6f0bf1622bac293f0a51623356f15c0afb161b8870a353cfd2ec3747e9c60b33f41567e8e33347283ac4934a1c45087e853cfd1be668869d65882489f156694388721be28c7e992628434c50ca25e64858a4a6883146690d37c71982cb81766489f99a2c453d973f43247594f10e628928c535e6149c8fd4d5b70374bb17e1d458854d4b0b34fcc095d324729fa3049aace878b485b49a9252c4574c90fa6285d87510f27e0d62e634cbb2b633a9eb0e65cc915f0ada8ad399725e23ca18af8a120c5f8ae8378da244c52c4fd0c39b315b53cb10d369c9f8a795b0ea6282850f082194c1334ef36c19a08f0ce1ecfd272304db1ca32e36ceb43d23)
)
)
)
)
(br 67
(br 187
(k 8 16 0x2ba2da8d86892552c52d6f0cf24646c314858549733846a86a8bf1f6679e69f83957316617e3845194b1f6678b78fd11e2ac598a594627c8d9e697827caf90b1a67d8bf06e85f14a5d95f1a67084f8d31520d314228c86b6e57c629c26787e8d5ada4e4a585f8cf17634c4e4810d51a2374918518a91ba3246d5749891b6dc52c8d8a593916b34c7e96d78c5710d5d4366d397f236af9c61a648c858859c62de38c8d99e72a1e19e28c2d64d4678d128c6085754b2ea6998a19e21e859ca3f4ef)
(br 203
(k 8 18 0xc49250db19a8d8ea9251e63354b05156d5043454b28c18f3662acf311b36cc1a9610d33cfb2823229884f442d312ba2ba8dad26c47eabe0b12b26994b0989a6af8505e310b57cab5bc57c7d8504cf5745291b15f4c460ace6f813d324a59461363f9e61f6708e5014c21898a867d91b1e64d834e8598f1e67d94617242c1527995f21647836d431e64d9566f86d8e105498a304649db37c9f4fc57ca58fb07e9f610d3ed310cf46cdf1ca13655872966978708e50a136c6784f446ce55a40db1ca9f91b314a33ec1c238ccd0cf314c907d9be14670a8a48c5a9fe036c9ca8a5ad5d0648d329ea2ada29e3ec64a6a6293d14b1924f4cd0b117253c668d319e728628db09b27e53cc91a67e8af8f30fd18a304ab07e8c118a559b638c38c3f95f0ce3eccf0cd1ca3f44c46798757cd36cc5a4a28628cf19a5196f3fcef)
(br 211
(k 9 15 0xa596f0cf0cf1b628cfb0f3504afa7e03d0b7a96b89450bf4fcdb0cf2363062fc548cf36cfb14b2ea20435464aba4c48d9c628227c34c4faa61922e664db733c12a514dd12533cdb0cf57c30651a7e70a1e1431467085f87f19e57cdd0a319e7984e46695d43ce33fc2ec2fc6e8b33ec27ed999e17e33cf34bc4f43f4cea9629e1aa3f54b5bc52cafa7e17e6e83f2798db2ea6154b2093aaa089fabeae8a295d16d5045749fabe9888794546cdf0a59e66ac858db13157c2cc18a36c6fa032fc46c7db1e79a7e15d2626f8e31f717e4fc54c53d8527ed59b62c4102574a79ba57c9f9c227e4f49a84954f366408df26285a1e0db58c36c5d94611b36c5d966296504f30a329e52ce33fc3ec5187f8e110d4c48d9be27e4c48d9e617e2ecb34bc30463d8309f9316059125e0f326c398e31a623db30bf3fcef0f306d90b2fc5db6657cb79632260d11c2374bf4bc7dc2fc5da8a1c2374b51467f84d8731fe28c699deff811b36c628a33fc9c9ba1ba6bcc995b38452cf30f31763852f0ff14634cef5cd87)
(br 219
(k 9 17 0xa596f07d8e133c6d8a311e46c46cf34fc564564b99b61c646d831815ac36d230c92b24d4918ca94533a66cb9ad6678644c4bc6eb847abe0bb3f4b597524a296c48c98d1272ae9312e6d9834c8f2be2ec5196b326a7a1e1ba2fc3eccf0cf3cd2f0929522cc19e6e8399c2135304e31ca8787988f1662ecb50304a1952284528b519e6e935176a28494a18fe1baa292f28cff05d8bf5143f8a305d9c634c518d9b2253c5d48daa687860d452de5d4aea82153306878d59835749fabe6f846cdb0a51660de324529c224a3f4db3cc2ed0b06da7e2723cca317e0e14947297617e2cc5d8b51468d9fe0709767f85f9e6978d31671fe64cbf89c86d8bf17638d1b2623c85156729e57cfb08598318954ca31a62fce125e10b5fca791b085ace216adb3648cc195317f1c62ed5f15f2a63952f71c15b3063ec71a3627ec992f71cd78bf63c08d96628cff2726e8929b326a54c9c8a297e34ce11cab9a1e0a28633cc3cce30f31b6698508e61453cd3f2fc1ac2fc858fb1bab18d312538cbb0e31ba3842945c8c11ba4fca908f17e384e508d94a3669f8c136cab0c51ba34c54ce396b2c63fc324dd57418a548e54c4a337c14a304668d62be52ce32e612526a798db15f38cd78ff1cc4f4304c51fa39452ce32ac4781b61fd3f262628cd14f296689461824c4d33bd87)
(br 227
(k 9 17 0x236799232fc32646ddb38c21e46cbf34c33c38d0f18946c69966067a1e37c7d9a20fa71843cff25e598b928c5bc5d90b0c91ca334608bb0ad8a9a16216719662eca30951824fd1b43c46c46c4fa1e28a519fe21e5bc4894533c28a5750f282236a59be6d8858f30e31767f86999e4bc570798cf1ca9f85d8e54bc17ea094b37c9918921618f52c2fd4128a6f85cd3513d6245050b43c344a1a5eba8262ba95d43c50c5fa361fea58ae94313e48d3f57c36c858b58c913236cf32be1923cc56c6094536c3ccd986ea16a786e9892ba4c55f1a30bf1363ecf32be9f9be16b1c24c46491b37c14a8684d8a33444f8b33cd2f0519be2ac598374b5176514bf08d8f34fc6f8a517613642ca31455a4db15b16a5a4a2aea30619cbf923236af9fe1ba2fc3fcb31ca19264cd312f09f136af9be10b37c8d9c619a434574a094521a6f8859caba8598c518f3f492810cfd1762a642c5d946bf871963176608668c119c2cc4f45156927e2289fa828d85585f91b294609be6da1e0d11ca9e86d9fa33a6682fc7f0c517e334f30ab1b61fca32be9f8668c5304395313bd87)
(br 235
(k 8 17 0x2de14634c4a88f0dd2fc598e505190b514a59c60d646cb78c4979574db2be24abaa1e14b35628cdb0e51c257c8597e1c228ccf4fc2e650c519c21462fcaf8cf3747284e50f38cff033cdb2966cc44cffaba57c54d7543c674ae93128c27c6884c8c11762fcdd14a4d46d975514df0b308598331ea796f1c22d26d89888990b2a653c98ad2af82fca7b069f9be1be3049293f0bb1411ba859462365fc529755145a9fe1752beb38a093f2fc14f27e674b39b654c7da362d2374989be64c514adaea1b329e8dabed5a1e19a5b4384d88c1bce64c9fb6616124ac18e33fcef0db0728dd1b68d9253fc518514ff146778d35cd87)
(br 195
(k 9 18 0x1831e657c2ec728dd04f8e652c514bb10b176519b636628d7517f236af9fe34c44c3fca283245fb36624359bf5fc29e59c9fb366fcc18dfaa68d9b61f6ba84fd1b262afa1e2960d65744da9e44c306a794b27ed9860cdb1323cdbf11b2ce4c4a7aa627a2163fd3115356c9fabe6f87e8bfabe1363ec798e31a6d989f8a31c61fcff3bc0cd1be3fcbf3cc4d86494607360c899769786ac8d8db3cc3444f8898fb0d656cdb0a53849f8a59692de2966cd3f3ccdf0df08689f37c558e116679a5e1be34c4f458d411695143792527e2ce519b627a4d4b0945146ba82fabe87846d5f18a0c51e6385af29e48cafa7e5d41b638d4f0be59c4c57528cff037aa63cc6988d8a329634d4f1fe77b1e3060928cd314733cc858a291b0dd44c4d4314f3156384236528c136c85a9e11356c6e91b30a57498abe0db18a798bb02e28d3f37c2163848d9be17e3844a826cdf146688b313e79a5e0a337c3ccb31452fc36658ca7941236b486ea8a6d8519312826cc5a96928aba837c8dad22d44dabe7f854caf92f6ac81cc19933f663c28c55a5ee9846c514338df4fcb58c2a9679885aa638c69b6628a18239466a361fc7184c4c519a519fe77bfe0c18b346cdb0d11b679828cdb0b589f95346c519b642ce12ea2a672a1e0bf2ec518e521628a79a5e1c227e52ce51ba13f2d28d9251e628cdb0fb1e652c989455d4ff0e519a2fcb68d79690ab1329f90f1b634db33bd73)
(k 8 18 0x3ccb7a9634c48cc18b30db1465cccf1e69f8a7a5e31246cba8b79312ea575410a9a363cd4b15d27eaf9be0df42ca789c9452bab58c88b6b7a6bcc4b1e48c1be5adaf3ce1c32965bc69b362165fdab0dd1815b4c4b1e1395ac608df6bc9f92376cdb19b2ba5fcd596d29eaf97543c3cc0e1152679f636c79a7e34c0525988f25e15d5fcb59b610b38c504979caba87d8e31b663c69abe8789f9812ea57c1a25d4f352c21e3cd4b27ec48a293f2be988d78549a250452dbb574df6cc17516a36c599aa05a9aa7097528c54d1b43c79834c529a22e4a08c91421b157c4c9ba6f8b690b2be2cc79a5e8984586e9461c64f8718e52cc1c238d0f0b346cbf0e32e628c46ca18a3514db0aea6a5046e50b16a5141f66f8db50d750bb23623c5a8bf57cff)
)
)
)
)
)
)
)
(br 119
(k 0 0 0x0)
(br 179
(k 9 17 0x1c211b78cf30bb36c3c65187f42c28c7999e24633c46cf35cd3f31e27e5dc728db0a33cc2e69f9131463cccf4bc1a636c9f0db1a61ca679460cf1a6708e51fc36c7291e17e15d60c919b32262fcdb0bb14636c9191b0861fce313134c15d494e11ba38ccf3242ba54ca095f0ba946979251aac594f42c3163947194613925e375131755dc9893e0a313e6992329638cd997ec780d12ec548ce94525e519c267828c7d99e6985f8a30de44cdb5cd0f05a9a236c6e819a9f95d3846d8e328a17e38c679ba64861c8d9462465d8a19b638d8f0dd1ca4947194342cff092a961766eca5ade1e638461d0b2be216304929772e63cccf054b8e17cdb4fc394216216b7976678db2263cc3cd1b4bc0dd27c419a62f263c1ba6a8192f242c9c93e7182fc6e8c127c419b609f2b66d854c6d90b2ee4f9c6394b308595325e57c419c23f8bc8b30a50d317e4f8b335432634ca99c2928c133c2f242ce30d338416642c60b1644cdb23d0f0c117e2e4354b10bb30e30433c4f9f613e878a590f21657cbf2340b313edca1e3c83f45fa9604fa7e7e87f3ec3f433c6d9662fd0f64419e868698b33f427c6781d17e2cc33c4fa1a6694210d1f63ccb90e5152598bf0f321698861c98b1644c3c66d8f36cd5d5041661824f90b3542cc6699e6e9be04e4a1152719161e6162334719be36c9f12521a394918e31b637ca297617643c48c71a1646cbf3fc67)
(k 8 17 0x44c44cac8bf2c2698929d652c2ec7da360d114a2da3ec7199e1e63ec399c248c6a8dba165f86790b18a5d827aa594133c6a90b24647852c5d0b32fc9f4fc0b994a67a7eaf8226434812ec8d85f9ca3ec6a45086b1932c6678b33ac0a59253447f1d65f9e60eb33c9f4bc1aa728811c61d635426a204e30c6294698830a52cccf0d348c34c41a165f81662d4d5152718c11d616a3145f9c24f80b527c5990b354e30d33847591e878a58b505a962304628a514b1f6394cf2ec2e69788f1e621a4949e8dd19138d63052976176918609c63cd8f0bb42cbf0711ba304628bf27cff)
)
)
)
)
)
)
)
(br 110
(br 179
(k 9 18 0x272ce99531a2363f59116b18e1be31c678da06d324678e116b234a902b2de9be34ca58da2ecc304c8fd1b4970d49821c236d390c12365cc61ad619236c70b720c337ccf1159901ee2e9596741769e8548ba1fcfd6648103f46d0450fd0bb00ada2723f5e53b2cc9952152da7647eb521fac8baa0bb16e33c8d1c20c937c8d8c11141e47d06fa0167559574634d797b0b98c36654513f5742ec618868acb3a5ec3b664599514ea96e2625cc4681762e9b69f83dd73514a598206109e5b9171864ca8614f31c52d0f0c722e43c2dcff1742e630cc393f2be7f861a1e0fe8baf644d1b061c8da8a5bcb710e25c286514c132628c669fe2de334e14bc1fe18e5183882d0a25b9c20c713e28cdb0872dc5d0699b630c994e4950e118e1867f830c8712e3dca313e0cca8662ca7ade2be9f8358fb27e31c898e31fe9c96e17d31c7b834c872165b8c387da5e4f8a5885a5e45cc33f41fe18e8586990e5b8ba3041a630cb70b712e8b8f726426421e708ff16e1144ca726796a07f16a2ec4b8e20d42e83c98928a0f4669be10b2d436c59b1a4c84bca298e2d42e630d9133a25c5ccec99131a625853f430a3ca9eb3230ec0a3618628a10b1923987a638678f716e5a9322c817642c619fa2de624c296a1faf09454f4ac87906733481054da94e4a281fec698e25c7b8c21c26243d19a4a85d8df132604ea8a18638df12e30cfd1841867e99a8694a22e46c878df0d30d343c9786989721e564df0df28c7f9861be5286f8a30f70d4aba54ca79393f4519a65b82dc439fa2645194323642c878272a9941296c392f2b63fcc32d421c6f869827c6d3f425c439466d830c9f1b67f85196e6086f50a86d3041467b87f1827e8df32475)
(br 167
(k 8 17 0xb78a3254d6bee434b6825cb722ee58b79451d55a4d69814c42943a95d2626f8b69311beb5836c8998e3323aeb49ee37c28d4b4bc3dc0815bc4b91b36cc725e37c8585b84bcc728a42ca533c2daa286107a1b4ae99215f2da34ccf2165a8ae8b53149906d1762a44fd830993dcc894b14b1ee5186786e49530ac8843c8bb4e61d4b2268d82ec62a1a46cc2ad6163146638d298a10644cc785299930ab190b0ab1f625ca30db216c39761766645a58546c19eea99952d2f031c61294c887537d8907347d9ee60d431be52c2645a4d485fd69246a18df6b4192a18b70cd3150d1891ee324a94c44c48685218e18e6d88d1323242a4b746c1d44c92e1be19d5d3046444b846c5d12e645992ba18e1853222c92e46c6bc858b7204a50c11d436638c638b70816bce10d342cb501328d89f174528878ea6d8ae8d342c6498a0c50ea648a537cfd)
(br 191
(k 9 21 0xbd875857cbb204c318e1d66d9132362868582dd6f2824f430c6d95f4e4ff0c11594e4a9a1e16a2dc50d5919a286b990b45c1b60c92dc51ad24e5433dc1be4b8a31823242c87598d0b71322fa54ca095f4bd3912f236e28618e13f42dc518fd1321d47f14112354d871825a86f8b484bdc51fa6745950c60553282628264b502b2619323047096a3146d11434a5b8e106286d39aa18afa0519a6953933adc85d93913e22e46c9f8f726414646c7fa727096a4a85a8a32b26a427ed49322093c2b49a93f4ce902d689f94318112a2d4b997d31a9c82ca62504c88609172344095222e3845b8fd1821b633c22b525640991e4db13944c668b5ab26285b89713e37c31455a2e3dc0125656b3047502a4709ee45c8791b5ac45c879024aaba2720ca963574d39774fd831391be3f4f735a64437c40828ce12f65b5395644e44e4e89915652f2be05496e28ce11ad3f4c4aa617b57c3dc6f983575410b52ba3f45745a81d4c11b4304b590b25e6d8ae9812647e95f6bd3d6141321fe4fc6f9d60648c111a4aad2294c099127e0955a46f93f634b71b9312b6a8619a38467aba56c5bc27ec6b3a2646695d564372674fd30a1431fab497b27e58d8d02518a3344aabaa087594354d0d)
(br 47
(br 263
(k 9 16 0xf71fe0fe3352f16d38a4e45aa8a6246084fc5191b286638304c73fc34c7fa2e2be3fc5196e1fe45c34d6b3dd7b0a903a9821e4b71462d46682dcdb04a8e63585b90628c4498e24669cb59170b757c28d0f34c5d06096f2dc2de2369fb1226450cc11fa6383f90b45c6995606da7e63c5b90f22e69cfd0fa93f22ea195d6249796b654372228c59912a4ae87f8c31922dc750cd10d31ca537c3dc8795f07d96a334b1a5e37ccf09e9ee3fca98a2a7e07bade63caf93f07162cb7117265390434b72166089719a9784b87f16e07f4f4979453dc2d43ddcf12f25c6558914128a52caeb52b98a286d296575d905b9537650d3f433c5ac678b345c4b8b70cf14a69c7b9162a4df0c70eb13d2b25b98f2be7f9770608b736c699773dc0da608b519a30d2f0d32728b85b97721645c25e2dcdb1a67bb161ee2dc549bea18774b7216234b585a86d1521b64bc9714b30cfd07ea1ac4b221ee0e11fe5b9bb1329c86188598225d2f10b0da2a4df0df12e25e43c7b96a1b4fd615af)
(k 9 21 0xb507b8d2a2eb98973124a8d29cb6b41ee4fc955743b22e88d2a43dc9f9171b6c28ac9456742b2a293d2a61b6234558ff4e4c107f8eb31663cb70ff0418db34e9f982638a5aee57c2d66d82c65ac951826d8c92dc2dcff0ff1a6bb9ee1a63dd1750c30c3124e42e92a27cbb0c319e5a83dca292a1132c65d8732d43c9021432ed0d06d91750c18645c7f8db254b721660a5e10b4fc3246d87f19e7b8324b711a30ceb2642342e8ae8fa25c18e30c4b87a33a30cc489743454ca58f712ec28812942a652c5587f21e698369823a8a994b0cd0eb29661a5e1fc45ca91825a9fa22e30e6189708b8d64c4a90b7b16ae87f8599863245b8ea0fe286638b306698625cc4a1a529be13f2a67b9171453fc2967f93f2f616f19e7b98f2be2de57cff2dc087174db1893fc619820cf2da7b93f2653902546094536c91ade1fc648758f71b63863ac7b96e7f98f0c145caf8858639b62ac5da7e0c71d62d455a7e30c8b9321392964a8a90c74fcc7946a183045d8ff5dc50c2ece13dc2541d64a89f2ec19c7f9820c31764a96a16a634a0b0a1432de58c675450f25d9020f72ec519532828696e16a33470a2e978515390b314a2dd9d3123040ce1fd0f25e33c33d1712e2182be648db2dc20cc71a645c5d8cf1743fc678c727e45cab11721e4f466af68d89e8638b71eecc9d50f722e43c5baba25c52c9f85049cb0e57cb7186186978ab06d3047500f43c85ac282dcc72962ec4ba1a30a2ec8129417d2d67b91716e31ce111730c2dc8b952304b53f431c598970c8a364c44b95215962d5d10b1863245b8ea1661fa52c4ba1a624a537dc7)
)
(br 35
(br 251
(k 9 16 0xda9e8f71bd614ae8a915f13d132305a50ff1b62654b19a0c499d18222b3231a6258537d2f0a92ba5f59312f28a3dca58598c3182294a28b50f738d3d0b556c4fca581694a174368a595d3158516914a5159d3f420c1854fc5d96e20c879fa4bca9ad60ad98b4f59915361411a1d4b70ce33c1143a9beae86d81c4590ce2543094a18a3a92e9c8dc9811693044c9890c71b645c9f95f4f43fc1eeb4a5e57cbb87ba2ee689793d0f762c8bb5663c45c7b9c6a182343a8ce9852da4b96e0ff2dcc307b9b626c619321ee51836c5ba1e2a6678ebabe5bc2d2418b33fc3ac718db4fd1b18308716e31c8b9862a4ae83fd1714a2dc52c8996631d1b37c45caf96f1ee58c31e8791754c9893f6243fc6f8eb15328ca58758cf1be1b46d85b4830c51fcc746c2dc1b46da36148d69a94c40b725452b3a2648115f1d554d894bc45c634b49e94bc4f93f0f728a7fad612e3043dc7590b18e2dc5496a03c85ac281e4c719a52c813aa529451830c74bca598a7e87a52f1022a4c18dc981316d685bcf713e3fc6fb9a0751b4e68d69022a42a5d926c27c7f8df1ee71826d5f28a48d6d50dc7)
(br 227
(k 9 24 0x7b8ff1861923fc5ba366089e95d0f230c4f44f56b3041b49937c15328ae28a58a330c4091b1c44ca5e0df18e9796b0c530aae8f712e0fe57c9f92f46c63c9f96f1be45c4b8af91746c30c8da5e25e4fd6b14cfd095029a7ad1831c6d0b20e254ada30e2dc7f8db1a666cbe94129616f43c8b8ff1be61b0a1be2c6679991812dc34a2cc6f96e6186e54131e565771eec5821c6f986f289793f2b657c9e89503a8c561456c956a60d0a28c55b4c5895152f086d84a94a12a3a92e2b2d784a83a83896e9e89e9452b6315a91e15655d4e41236146bc5b5873ca69d5b4e461c5a5171fe4bcc289caa630eb78cc96930a3f55f0c112aaea7a30e35e9e8f73229fb1222630c3a8a507e87b8ff254b31061d45746192f312628a08c131286b0a824264af8a51b63a2504168450971b4c68a51fac281e46d35a62a0914c4bc608df14ae68ae8ae8fd146a58c6a82435a92621e16641a63045b8810e26244bba60da988ea4356d0fd64615169282784182b4a364e427e52d1b141296618b58fd272ae86cc6f92f7c5596143f4c293f2b254ca5828cac95330d2f4345a42d256428d3915f2baa0b163325642eba6c28a092f435a30619454bcb59396bc31ad695d21a175a931228a5044c9894c42dc7b91b12f32646ca29fa5ac2e89f9856259176457c2262255f2eeb496b15f4fc4fc4aaba5641466184fd6914661d1b0a53f54b06d8c31fe33d5b2da12a3144b95d50539028c8987f8df52d1b27e3f4978978a316e3f48166437cb793f5754567417625c3f96f3dc758d32160b71868d9fe2be3dc5b8c71526f830c7b8b705225c8d881294186368a916e5a84bcc31923a93612e1ee25c6d0a50ea408a914c14a2d55f34e5dc37c609fe3dc246638f71b63fd3f38d43)
(k 8 16 0xae8a54f47b94b0791864c45f58917d27a58cc15ac2cc282514df0c152cc307320451460a6226430a5a9a531ac48514df44d2f0df0d3614ac8678db0e6384acaba30a6a4ae97b302c4a722ee19252c6d8a5a5e5acc30c530aae9fa09f9453142ccb5886b124c4c294a6f8ac95d28a5b8574619315acc109916932a514a53f4574708cf15d312c2a72ce809737c5a932978cc95d27ec4860caea8a624ac8618ab1b6a59822be43ca28f714b2c65142d4814bcc493f3f42be52d2f2d6296164fd6741b633d5d4e5d90ff1b6324324529367847fc136514b767437cb798126421ab4981305310521fa264810d39b778cbb91710b4bcc307fd3d6646950d6243ac6f8609fe25e66c919ee45dab0db1a6c78638a2a2e18e25d3f1231b645cf738d43)
)
)
(br 251
(k 9 20 0x1ee56c9e93f09b16a2d66094b0af9324b87b8972ec332a293d2c654c5ccb32dc66a5e18e25e3dccf03ac955cc384bd8973125058508b90f25446875574234a92dcad8694b59b63fcbd9829c83dcd58e630cc787b8ca9b66dcafae61022dc52d5d6a431452b3a16e57c18e1694a1b44bcc561431cbb95f22ead9fa19e14a33cc28c531c4fc6716e3dc312c299d2b657454b566f87b9171fe1922dc618db2be4d8e30dc9826044c9894c504835ab4982264c4bb22de1692545498231a9c89932a31ac4b9aa189f85ed390753044cb0a3f42729199b2fa514a99415b44bc9c8a9941384af852d6932a54c9c92f3f474589052cdb2be9782dcdb19e3ad393266244fd6b5cc2725b9b713264c7e9892d6ec834a57cb74e44e4c13266246fb9a1fa05d0da30440a5e19c3d8991be398af92f34e52cb59862162dc4e4c4b6e36c6255f38d3d0df0f610219cfd199306654c4a5e5ad5b6bc3f47447eb0a30a4082ac2e93f2f68d8993123045b8d588d4e4b592a14b1b633d992d2565452015b59d09916d6745145495d304c998912f37cb593d0b59891b660d5b38d3110b19e106624ff13f1fe758d59953f452c43ca591754cca9690991be4e54127e1564bccf614ce8978eb4c4504ac85653f28acc85653f282d682e952b686d8bb18625e758cf1fe37cce8ac8a928258ca29535b4531850a98cf45c638da16e33caf8df13e45d5d14b0da1e4a926cc50638f71763adb70ca9895ccdb18f312af86089931241a091ad0c1102b4989152ec8dc8f729632af482d589754655ad73442c5b8eb0b71d64e4609fe24645c5cd2f3dc6f85dd5f38666ca58f76ec530229b62a4af82d4a973416a54bb24d880464cbb89722e7eb3222e3dd392b20f727accb121fe37d5f33622e3dd23282b68e350dc7)
(br 263
(k 9 21 0x28abe99b27e48ca994119513f156654951391823a861989295850a5a5e43c9fab62364fc4b995312c88d683c95218e45c4fdbd09933d853147f42945a8c33f42f637d992b26b4c0a722d626cc11952be5a5890369b62a4af8a68246946b56932a186c0857c4abaac4b9a0a9754f49ad32aec88b8c716e12a3025a8a937237261881312e68f76ec7183fce7b32624ac8c697727eaf840a465056d0c716e2ac2a4df3126559150c2be1ee3853f3f4c48c11690f74fd2f2b254c56cc986f9771ee97a962b2604c48c1189804ec8186dc96b1367e899644314b7ada1fe31c7b93f66c3122dc61b22304e350d0d0a325e5ac4bc7b9be1ee37cb587b8df7649915b1831ee4bd4516b4f4694918978ff2de68d69302a198217308131a8696d3220a92d5d550c36d5b0f754c9eb1205d16e36d1b0db1fe4fd6b15f07a2aca28c150ce306fbb22a62dc6fb1228a609669887f90f1061b62653905bcbb95f22eb98438ff31ec2a72644b709c9932d63146da1e1b64f98f10f1b66fcc789f45caf86090f0ce9f9fa18a1fe1826d90b31c27c3f46098e5589c8972dc3f46243248593236d7312e598a598629625c6699e9786189b0a5b0ead9910ff186324751890fd31286861b0a528ac92f314df1c73724e46088b8fb25c4f4635c54022167e9863666358906e4c13e2b498113227ec4a620f71f652d2f0db1d62ad3f2be2be8b86d8c3169312304b73fd730c716e25c5a8c309716f30cfd0a96259150daf)
(br 227
(k 9 21 0x12f3dc8b90f19e5bc28a52c9fa5e5bc46c519fe42c6795611b43c3dd3f5ec144248868a52cc638a937c083146638c13fc5d83fc9793f20c3129796b2ac0ae2947eaee1ccbb3dc2de879a61fe30c4b9d61461069791b33c2a4df0df25e0ae19a2d4510b50c22344913f164fd0df2f656c574c2b5e0a31459d4e430c858c9304575892cc1ee33d2f2de4fc698598c33fc6f8a61fe37c3dc4ba7e71b6e21e4fc978cf1fe19e6f83f8d31be25e204c718625c2d4cf6dc6d11713e236678df1391be32452cc30df186858cf4bc3dd6f13d18215d31c4b8df3241b44b8b533d3f2642726183dc6f932648c110b1d638438445c669023020e21758d6e54308785d1d65b8e108630d390b71568d92a16e34c5d8c11326e440a8a08b92f2dc218c350cf281530b2ac92f4e4a296e304694c6981312a1b5e185625952d425e2b86190b19e4c8669be52b9a1fa33c14b1d4529fa1856745adaf4e413e26cc109f2ed433dc10b34e66d3f1fea18a32366384e48da1e1364f8cf2dc32420c2989b0ab1325298e18e334558bb2964f8cf075ade2ec608a32dd2f1392362dc12a5a4a298e1734e46f2969785299e3fd1736c2865b85a9fa46c4e50f050cbb2dc8ba5e4fc46ccf0cd3fc6fabe34a6544e5813122a43fc619b922e5ad0d0c321615f60cac8a2a5edc8b4ad6ce831cff1be33497a621b612e31c6d0b219c234a996327e868d2ad60ba54ada2163fc12e57c8b9b634c7583f9fedc8758ff1524c4b50ff5ad730b4a96564978b591b33aa09390f291b1d645d3954d850a32363fc30cdf33c60c8b90b1811591b6cc9831462a56d08d1465a59d3522623fc3f887adeb99ab19d19d5049c953614678a60df1822d4548791761fd170a909914a1ac790a21b4c704925c434b726cc5)
(k 8 16 0x6d9394fcc715634c5a8c350c26c27a6a50f2ee57c8bae62de3dcb18ff614ce83dc758c53fcc795f22ea196e1ee4fc36c3fd432dd6b0c9b664c4a2830c3089750c5ad456742ec4b95f2a6c49630b327a9c82f6624a198e1fc5a9ee30c858628c93ac9919a978cc89527e56c2290d30a2f63154b19951406d8ba638b73fc4b8648db34e25d3f04a9b6152649ee1fe38d1750c45c7f93f1ee16e9e85b90f36d6b0e302e92a1d4db0db3fd393041ee8b87f1cf3265ad0f1f112e296618b33129784ba7e2b617331c4b94b4bcb789f0974fc4bc608ea6d8a29852961368b93f12f27ea198a22e42c758e327eaf9fa12f31c549cd0619661d61449f1d4334c28418cd434a50ff9854bc45d4b19a62830d1757cdf)
)
)
)
)
)
)
)
)
(br 102
(br 146
(k 9 18 0xae90d1392862e94f3dc18e28cb48c52869f92f23652c6982cead8cc9691829e8b391b34ea5869c8353d0f16707992315cc708125c3068793e9f82a64f863b46878f34bcfd1433fc0814fc20458a9653cfd0b488752d430918bab68298a78ba304d33dcdb0db19221a0ba5495d3f48d97b04bb5e1b359cc798756c174a915b57418e3688d19208a548c3aba9e861a5e13914636c41b2e2a6b397b52ca7a1e27e197604bc99d56d5f08698e30c368798650f22c46487f88a4b89f90b575690b4aba16933cc38ba3fc529ee6f86f90b2e63fc19e05db329cab64bca793f43c4bc6553f5cc4fcadabeb3843ca593f2beb38ce1be12f52c6d90f1fe57d3f16610f1e63fc8756d8713f19e29459c15b1b4a333c5286795b4fc97851a9e878adabe6385294f29619e699ee708af8cf06d8cf4fc46c5184fca792e28cdb52c6184b95f29e6990f65c182a5939043a9643caf8ff4fc57cae9535a58715f0af8ff4fca799243cc705cd4b27253ca19b633c5f8d33dcef)
(br 134
(k 8 17 0x1692da04bad2a198218e296a196d0c50f717e33c5d192699e61ee3145f828d1703155d18620452a1e438528b11663247992e34e5ac9f047a1e14b56cb1b4622eb78f313e97829ec39bb294504c524621e53d5b31c29e3226745531a5cd693dcdb3f429e4fc9e8b593f0baa18a53045ec2f631c1b2a6a18a0ada7987b93f06b10f27c639b610e619fa7183025ec8796d324c117e1825485f89f95b2ac8b8db3f461897050cce8879822e8fd27c5506390f27c3d8ff19e62836cfd0db25c5a4419864c40a262825d6950cc1294df14b2d24f4598a32863140da8b97310206f93e23c61a2e0672946198e2a8664d28c345cc996705da2e59d5b0f34fc653f4e1)
(k 9 22 0x2f65fcb5837d8728620d9911b1ee4a821e8d87f9e64bc7b81b6c88da074649becc8e68811921244c55f57454aea32e2d437c8baf60ab42c33cbd96d2ba2a4df1ee8782d4cf2b62b236d0f1ee6987f88b96338c063a1ead93f1b4be8a92ba6fabe9c8cc9591921ee36c9515221e38c678f315419e19c7b8da529823523326e42c5a90b16446d09f1922c46ed691b32d2bc891a724fc26c3186391727eb48a3664084918c92359d06493927ecebd20c6234ca8b225e1b62d27b93f0d31c63bc9fb32ce9020d9b326a47d182f284f831c4bad223cb10b20d793f36d9920427c3dda932a6049fad69e834c64ab63049f8a9a461656d0b12a628c618590b14f5d50af97e4f46d8c305702a1562e82d13f384648919ee548b69d504f5993dcc911a3684d8db2fa0da22460b5207ba7e57c879673253d5740ef45c4393f1ee22e3dd23664b480ab23cdb13e4fc7bb52ae90218621c971942fa13f166b69692049e9c21745896a0c125e4f823cdb1ec10621c479b655813636c638daad81be28c6d36c9708b9b69196262817e30428814cdb0ce2c8890c308f12e22e3d9b63dc814f4bc82b82b9be3dc778338c712e20c510e10e34f48108305614c7c53914362c596745a4ca95331599294fd)
)
)
(br 90
(k 8 19 0x2be3dc698c322e16d0ff52caf9532b69c9430afa7e50c43c8d95f18634c23c7998ef18f715b286bd843c6b4aca724d43eca933c3664d45499eaf8fa52c0cf3dd4b2be3fc9cafa9286792f27e30c33c61a9634caf80f64085915f145ad14a2ce2be97859c813fc8b8c318e36a7214b6044bc63a723e8de8c09bd1b4c29690fac4a7a21e1c62cc75857c9e9025297d15f4d4c7022c5da5e0de26d870b31fc5926a5f829612c9aa2e5995f34cfd02fa36a7a9ca8a7089c83dcd321eb684f8950fe2fc3cc5b84d50f30ce34f42dc7d014a87a6a52c229c63dccf10f0e652c618950528c343ca5a6aa28eb0cf4941744f87b9c67e9820da45c0228ba6798e2724b8b73ac56c7986394b494a29c23f4c5)
(br 98
(br 126
(k 9 19 0x14a2d614b294434a0ab66199316e8b8fb0a516e858a909709732e5ad0f10d27e56c8d8594bc1646090d2dc1bd302624d4a96ad95f2468b820cab0de23c28c6096e11e31c31d231828b85487b14637c28c39982438ba12e4fc63869c8b92e31c6d0c717607125c638f4979164791697958505d8ba0b725c6f8f28694a1366140f2868bb29452cc126403b37c3881cc710fb37c6d25c5b838a1a06d1ccc706245525c3d946589b615218317665d0f30e48c972ee0ba5b99210e01998e2dd3f25e39854a3652c2dca309f0c3282368368a531c1eca937c1be6d8b7324f307b12e3041b628cdf18253c2b66b4589b64b9771b46b4b58b213f073174db18654835a3988725c3f88b1e62ac618bb16e5dcc90a531cef14b2822fc0ea648990372a5b024e46d6152f0b79be2ecc32460ef1648696e19c0d4a9e4fc97a8248cdb31ceb056c918eb1744b89936c30c648db0c28c91626d92e77836c4c9820c713e79a468b8ad8c143c1622644389f18645c9737cd3)
(k 9 21 0x25e4ba9653c5dc6b5172fe2de664174cca2eba96b04b9be2d26d8c71973ad2f0c70df45cc12720df174664c92a54530a1b65642b2678c322e6cc43c8b9b68d88bad61d637cb70b5a1e33a77a722641be3ac5b8ba264c10758ba2dc1b4c09796b436c6f8e160c21e4fcbe92325c0f45490f21d4b2b20eb48cb485a48790e25c28de552d4f10f54c5d4c1999199564bc97d4e5255741be38445ca32ee2eebda9629662492a9e1171f6778ba9312726f86f8ff3054501b4a318e3041b4b59a67785150f29657c5d53118206da2e33c61a96ad9be14b0c72fe78d4f2de2e97b3cc2968b8c72b6708c9575350db0f63ac548dd94f27e1232eea182e97712e6f4bca7ed68a91b4079162b78918fb6f4c71462a64949ca1e5ec57c87baa03a87f9172c4678c937c708dab1a6a05d754550fb18243c50db90ef6a46a44d59d282d68174db27244d9902eb3226459036c678eb6e4cc8ba54a8a6956d033651885982438b757436845c6d048a2e2dc4394606d304649a616e7584e517052a2e5d8871d670821e52c9c8da27ccf14a2ba6088716e6fa8a13928c33c30c438ff192ad8a59822dcdf028d4b2b2778fb34c1be2dd7b19e79a6a4686386149718251923057436ad26149883d90f16e31c4c46090e2e8226a794143ca58910975a4715a529431c60913264db13f21e52c294d292e5d41749f975624989fe07f21e4b8b7324197564c098730a5a492a964c4a194130cdf0898fb21e5049f8beab2146ba9be6786083249721e0ea8b9be698574b79352866394b061c6b312574fb192097ad25ec7fb3a265412966f8ae94b0bf13e37c98a2e699e601bc399b633c990db28252879962638264528cf2826f86f8990fea192e1f643c2654127e5b9d60c71b437d5d16f29629637c6784969452d5d674286588956243322a94b3720f2564a58638daea8cc94b2fa674ac989575253850d)
)
(br 126
(br 92
(k 7 15 0x5283b3ccb18a30f70bf1de4fca516e23414a25c8b0971d64f84b8a31b4df3241170de21c64ab62cc75845c26a8b88b89f25d8552c5f85da1a529be618c107d1d60514a527eb39be7d97d2e60eb27a42cc957c2dc798c33bc514bf2466384fcc718218214a21c9a8bf31cf314b2d23bcc338c2ccaf8e31d63bcd3)
(br 96
(k 8 17 0xbf16627c3dcba96e4bc1234d4a28fb2d25b83c2bc8a34d43290e12e2ecc90b71ee2469a9323ca4f48b9d90438b712e3e8baa4a0fb1925f45d086b68b58b730245c87a7a549ad14f14f3e2c0858ca294b43c398a35e45ad3d14b56d351d40ab2d62cc4f9ee3a8da1f622e54d3d2861a91844fa9609717ea596303095352cf709716e42c3d84b93e87a6a1632364783a8ab36e7b8da529b614a5745483250b06d4bc4c826c7d10e529b63bcc70244f71352d6438a98333bc750db16631c4f49a8ea4c83bc879b61b46394a1ee43cab14517e3bc9f9692dc21c8d05ba7e1522ad0f42c1b652c43a1e619c609f45c0a3674928c952cef03dd250c921e9ea6a1de13e3cc649ee45c6d1d4d3)
(k 9 17 0xd49f8eb0758da1d62c8de5f8ab1022b63ac7198622e5d85f89293f1a637c164ef2dc28c873240aab495b0db0aa53c9c85ba824d4c709a9ee3ec5a44fc918bb31c43c4bcb325cdb1e63bc1169f87b17625cdf09b1662dc05b8c724639aee25cbb204369d6648fa0aa5dc7585bcf70a29ee14c9f18932659cdf2ccad82ce368b337c8d8d31d643cc30871c21a67b8971d60d3384204eb2dc2dc559de04f1d63bcc316e6f9923a8878b7053ccc9ee36c9a90d10f1ee0bcbb244bf05537c4586f88f03c86d09c8f22ec816cc869c517313e9aa1e0eb2e6869d5236a098e2e610e46c6185560411e1ed0f29e4fc778f717e4b84197618e1fc3a87b85512e2beada6a1671ee17e4b8dac282b8870f30aa4b8fb1ee869be02c8da1c4c71be7083dc46c971b417e4b8c704fc6131c4b8dac29d66494a13531c6f46652506109718e37c75a8a4d42ec708eb204353243ac13e7b992174650618c202b95f4fcbf1662ec8b8c33842fcef1d638c8d15b1d643c28a4b89f9de27e7b89f80cd873dcad9d613f0da0cc4d8b270816e7795d4fc368308d186b56c970b73acdf324718ea5481f4318aa12430a9a93928a56ca098e2fc19921e36ca526a5f4558bf31c6d18634c0df4d4790da0832ce45cdb16e27a9a836a1a698ea14a46827c418fa0630aa1ac778ea1b42492e09f07a3e8972ec51825c3693518ead83e8a50ea57492ad2614df0638811ee2a85b4971461b47511a0ba529d61be21a43c778df1d4d3324b1)
)
)
(k 9 21 0x6f9e50ac8da2469a9855f45d437c7b8da1be678332879be42d3514312a75a7a0da754c68952342fc63833d8d0da3e8604de97b61463a7a1be21c8d38418e3696226a5c813566475aea9e88d0aa6482dc4fa2e3242a43687f8f319e15b2ba70d4b13d296878bf45c17e36ad227e5a4b709f132439826f85b8a3135674146798cf18617e4f5170a92dc439827186789e96e52ceb09f18f3243a86389f9752dca983dca990f3247f8c33044fca596901ccc74fca58a793f5a4bd992799c613e2fc518d316e29638c5f97618431c9914f21e4943dc7f8b4a96a184950f4d4af9926d8798c313236ceb2540f709718ece8e23687b8df34a2a8136a18f331c9916949425e7d8ff2463cc878eb0df0f75a49796e1ee18e6d8dd8831be6499b2e62de91a8628648c678f31c69a86f8e306d2d23ac6fa869f81286f8db3ecb98eb4f45ec6492326aad8878eb1be1d60da6f85b8eb1c64aad226ab193d54c5a46d93521e5ec758a186d38d4b304a504fc4a98e28c991a64941ee2341fc21c8b87f2354b17e6f89513516e2864f4a593516e529b6079af65a4df1ee699825c8ae8a50f32bace85b9355d4929621be3ac5d8a90574df4f4a59433122a8750eb15230c6044fdd513f5756719d3aa43a4a0f316e13ca198e34c30c518598db1e6638d30c73ad25254674478f31be2043aca586d9be24437c6d49425e878bf624a53850d)
)
)
)
)
)
)
(br 66
(br 213
(br 139
(br 110
(k 9 25 0x14111b52ca293909b12a16d0fd5149c9432cc5d8d112a379aa1c634c4a9c216628661ce30e32a44a837c09246b2a354b308b272515131632ec26d0b14f28a54ccf05147e92e2545f0e6698868a9b0e718718b32c615834ca18b342c898f714322634de31c6f7826d6331e70b160f72fc1ac3f83f90e6982cc45892678ae94538c990319760d625472d6727a2fcd30b3a864f4e357c37cc52dc50c97859913132043942334fd15350cd309942c5a426c508b699aa095337c13d5a54338cb70b184b504a58a5a364bccf20427252c3846790b6749899a3bac88688811c69e8678e34340e22cc5bb8a42c4bc9c91b33c2b0cf059a1a6a9320bf16e43c9b13910b4f4e357ca50e310f1c652d391820cf0dab494b37c2a644cbb1430da43ca59be21e7ba5eac82a62ed6f21e2fcaf94f2dc5057f0bb16652d431431ee43cac95d38c1ee38d3933d230bf0a29393dc4589b21e5b86883045b95f5a54328252cdf0b309b17e5b8e119e8d9fe17e28a53cb18f70a52ec18a264bf10e25c7b076cb318a4394f64c299fa2be26cb194f09b51458cae95918751457d0f4e4b714b2b2514c10fd1ee32a5d84b939294d513d16957c8796727217e2cd4b10f17e3fc1cc59a965fd451451822fc718c553d1b1a52160972d27f4c2b161828684b98ab185305f8972ed134bcdb)
(br 90
(k 6 13 0x1711a2784dc99906454530e56cd51233cc7095f4d428a708d331466814a2c50f2365a4a18f338c16eaf90f05b982798f734d3d02c84f9233dc3dd35354294e118a57cfd)
(br 145
(k 7 12 0x6999d0468cd34c6da7229e718af8a31c67f853cbd94b34c7fa860db1892fd4b16f31e2fca19a67989a9430fa5b4669ee02fcd3166a5869a8656cf31632961632b6675410b352ccd29e2fc6c4ae99333a52c52caea72629b616e314674bf14114b2fcdb394fd)
(br 135
(k 8 16 0x1c24bd451be26a0d2af2504dc9915156d3544d46a8df1f44a8a51ca14636ca79312826682be5b4d288d1a62fcdf2726889792a0d117e262699622dc979ca362254c126a9e8a985a4b696f16ea095926a2c638d4f5fca584d4af9be3dca993d262ba857d6316e14cc081be7099752c5b9465643dd3d17654d2f43414b2cc9c9b642c2a65996e2ec5f82dc5d99a1b65f9c20e13345f9ee102778d697726a614599a60a515228c6997e7285197317734c4e4a58a59be599aa0a296336c77ab65dc2b652c9c98536cb30ef1ca37cb7314fd)
(k 9 22 0x6081faad9b627c5d8ff18230a7786d8c13ccc507e9692726d8bb1fe3dc03336cc79fa50cf30813bccd05d8df334548a298a708ae8cd33c1b6598951ee0598a32dc798ff07e90b26cdb2244099a2941023fcdf0d536cb106d962254529de1b6216779761aa6780b3434df17633cd51e63bcb90a51621466a8cf1b6728434a31636c41b6ad90b2ee7e8da93130a7283943a8b728c459433bcc502cc7b8f3664ae8810e11768699a1be25c5b99e5140ef2ec1be6d89f1e65999a2dcfd19921a3f4c52842dc2ba2dc40a7a6686f99e10d14a678cd384334e50b688696e294df19e394799aa46a820db37c8d9451fa58c4347e91b53c5745d91b1b52b65b435a5b57f25e9897758c37d6707e96d58c8da9ea0837ca291b1e61e646d4156c979392eec3856c2dc7f8db58c85a82b984894519a1ca3545a4cd2ba0812e636d2f434e106695d2e6728f33bc9e861d5d1c34f5890cd2d21632d2c2b1e0a1614b49b67ea960ff2ec6d8a09be14b2823f4db2623fd632165cc4e4e357cbf1312824344c460a7a28227c5749e90d6141915d48dae2674cf09e9ca3549aaee4c4a30a98b897350c6d9892ea868519410b7434cd0c12629eb62185504af9772624d4a19595ec3ccaf9430a998f2b22fcf3079a9654d750c595929e3ccb71c2a1a1a296564a99412364c4a19ca29653c50ca995d2dc434a7b1e6aad20db2ce5bd9d11a7f4f28ce8989e66296d27aa286045086ab22a5953057d3d28ac39530d519a28a5c96eb485a4b718a4d41be2dc4387f334614c536c36c5c9ee5984b8a30c51762fcc2b1e2cd773f4d3)
)
)
)
)
(br 123
(br 186
(k 6 11 0x50c5dcb99413cc2dd2f0c91c652c5f9fe5a83ccb52f643c9c8a10eaa1e5dc609314f4cd1aa17b354928eb5741d6a98fb0fb50c6c4bb90f52d0d)
(br 109
(k 9 23 0x2dc4d9451410bfa4663cb3a7e35e2a42dcd10ff33c384528cf2ed391920b74fca59b118516d1743aa726e4a29822c65cc63c649f60a93259d028c712c65b899192305ad09f09f3046d4bc146294a296e26cd53745744da6a13e2944386155d1023bc4786b0204eb32a6cc5294225e37c8310e2464783986311e77976648528d699126a322a08c9aa62ba54c4fc6e93d372a2b2a13f2044fd855841ec7988f6bcc92cc24616728cb31de6489134c27c2f88709635e63c43976294b70eb0ae9d61cc655851850da5296d0fa508c58eb15d28a54d950b1bda1b5af2ccb10a30359421be4188f2ec43c4796e16e698b105328a719c226c21e5d8dd1366a9fa10f1a67e8b91a225525069a9e30258d531ba1ba2c45ca820b9504a994f574304598878d11aa9a8dd0284bb374589faa5a1a2823746492305b8ef1c29f94b0dd14a9c94121a2c252c58d4f4941ba504b70a654d2f1aa878284d992f58ca7823cb30239ba528b109ea7261ca9942408408a7b321663750d6e43740d661c812849b3f4cd)
(br 76
(k 8 23 0x1231669f8d98a90da1fcdf0b316e9c92f0ca6e8eb26a4940812dcdd2d45c8ef05b4a117e2e43e85c8a10ca408a7b0a758df0d29025b448c0cc05e43cb3204b713e2fcfd18228254cdf0b313ea192f3744685843e96e4bccf12f09796e4092a0bb2e4598ef1ba38c6794a1be2cd350e32d4c91620b916a6149a8d312a38cc91be0fd324ce94a27a608cf24a434f305f96d1645c87d0369721645f83e8bf27c4d9fa09b2465f8a5192304dd05c97b34c48cc29fa26d5d07d0fb26d3506093643c588dd0f311a3f44f97e2e50d09b254d5)
(br 197
(k 8 16 0x4d49c8a7a1e64459d7328631e584a29391e71666444e58731e87887a9e30e192c29311d6378a29392963daa62de5841663bd6f43cb99875dc10f2dc2346f14327cbb16328c2e61ac20cb73749284799a7086e82045c8952dcc93ac334929de2a650c39861c2789f37458c5da1e3667d96e1a22543699d1bcd514b14b3ec519be978a58bb94b25e3865154f6cc3ec434b19061be598a31ec4e459c97a96272b994f54ccf0d2a724bcb194f30e574a18c1ae61be50d4b3fc19d5149cace14327a64ade3fc9783f4494b55dc4bc2ccb564c15d3f58161470cae8cd33d4b3cc2ba2a46e8d30f31aa7ea964c40de0dd324b7166b7a8654d23)
(br 219
(k 9 18 0x4345993128637c1d621c6999217e38c21cb352c2d5413cc17e3ac4b8d33f45fcb7a8619a57434cfd26a7984a88b355230eb2820b5344bf19221e5eccd1253846e81c6a19924e4928b928c6f9fe2c6978a28b6935354ae89f8d321e5050d17b2ba6680d63245f0fa518b50e1354979ba678166648e30eb384fd0758f334460a1a12f21e6888b15353cd50b308b1667e99a07b12e3acc90c628a3f49a8cd0879a221a334950e629e4bc8b354374e12dc52ca09e62c63acbba4606d1a24bc6f9ba434669fedc8bb9b32c653c1ba648869aa978ac94b3cc3542c2648a5375230649ba434ff6145142f85325e0c12dc798978b70d33cd3d0b1334294dd3443f438d3d1a63749895202292f4f49a992374708b12541433ac60a7a3f4669230f634c6e9665a86a843d3524a5056d2ba19d116518a114a3fcdd17b3343ac7d93521e5ed0d0584dd24a37c7f366514b31de6790616f48ca98cf25e34c718b08574a2af619277bd2166ac9350b326a2a5235dc2c652d2f0a328a67a9e30e25e25ea59872d41592ccdd1c6879453fc59ca793f1fe25497848cc196e3cc979fa5147306e92312a5143f9462462a625ea092328ccf07e8cf324439e625e77843ca59fe48ca99c618261c3fc689e61e65146899233c7e87e8b7aa633cdd2cc384798cf21e698da1589794b1f63cc52c678f33040a9102254d12dc5d84a98227225e37cbd95225ccf37438447867a1e66866863cbf19a708813f45649a802c9ba43cb724619e3cc9197e5191a21e608b91626885195d1c24d426a868cd6e49535441)
(k 9 19 0x3acc9a864c4a98c283ad434bc6c46492aa08c19772823ac504cf3367d89e9b10d544c6f85a92225e324a79faa583ad6f48c3846a93126a53cfe9530ff19e4bc5991352d0f059d615049a87eaa6246374648928f32d47ea9629e2cd0f61c30433c609ba334694d54e41fa37c899921533f4e10df33c6a8ca89125454c7fa1ab1830ab0a824c49a83cc91adea1af60953746a9710b9a5e1d65cccda86bd9392262e27ea8a24a4e4518a29252f65bcb199e54c97844c9f0d31c60be1ecbf3cc2fc6f9fe0df34c614f333c3fc9b25ea58978798cf25ea5b221aa37c6489c9fe4bc6985147e99279a8217f2ee34c5999e60cfb17f0648d53f46997b5742de9f97b584988cba725649a8b19772f2a595317f2de34d4348c163226c18d790d5dc5996e1de37c598f61ba1de2ccb712f7146499e1773065ecb7971574a19e60cd21abb857597614a19fe26a19e3fc910979ba2349a87fa7a5a85a8a18d3375450f33f54b0cf0fd1fe384778ac8fd27ad28e225e25e8693158c374b343c28aa797709f14f2dd2f08f1be2dc6493533cfb0574928dd58ca194b4fc26a374a19d644c6a87eac6b786e99d2babba464183fc4f94617b28c9a99e19e4d8354cf44c1fa33cc910e7986782fc4dade59cf334c14348c7f8c119e6e8d32cc29650cff1e629612c4fa463ec53ca2b22718979de0c90b35dcb725e3cc374ff0bf13d2d44e4a192f5143ccfd52c3fc5b8979311feb18b343c2726785ba5e7d858d3f0b32263cc7fade1ba674aeaee91906158a79532823347785f88337437443c919462c41d49b0d12b24d4918da16e4d45d8e322621c4d93e15d2dc3889b254d514b2821a22fc609ba1baae94510f4f49a9250bd8da669fe0ff1766e8b712a2c49a9251fa162669c21fa19e644dca4619a2e4678d5504f3105e3)
)
)
)
)
)
(br 91
(br 119
(k 7 14 0x2ee53c38c7e8c557d3f2e64e4a28afa7a1ca674b693d0b10bf4f4cd0831460bc5d8e53f5410c50db3f43f5411c25081cceb1be4d45a40d6758e65cc418f33f427e04d90618cbb1e637d3d5a44f4a093f2be7e99a6483155d0bb514bd86d9fa2de53c6d9be3ac234b6a862163f4708db28c799f628a4fc6145d84b13642c5b4e120c5b46693d54c24a39462a160e5334e128d0f)
(br 159
(k 9 24 0x12f29e58cd98648f35dc5f83fccf12f37c6a8f350419a6757748c33d0f0f30eb0cd3cc6a90b1775ccbf03587311628cff0ff3ac38c5fa166e8728608e538c6a8dd1fa1ca374719d6918858ff11e1d659a1e06e9613fc6a99e0d53f4648a328a33ab49c60c928a688cf2827982a431a8232e5e4c28cf5a4df21e4182462fc5fd0f394cf0cf3842165a4dd1921fa5652338c15943492ad23247e94528279856db81361ba1740dc332b21ba9787d09b2346b12a1ba3a82559d0fa50c7f05faba928bb16a648cf3ac2341d66e95d21a3f52338c26c598bb39428c167324679ba3945990d1e6a09be4c8f18b336648c176728b319248c3948d9ba7f8b095d1fa46c12a2fca28254a2b6e648ff29e1fa46d871ac3fc37976c18584a18e53747ea5e0649631acaea46ac9d60cf2ba728fd1aa858ac828c0ea8a564ae99225448cac945192688a08c9384f314f30a09e2cc11a7f90b61c60899374508b89871a26480e6858f33f41acb31222e24f87992f4342164b8b317e72a826f98a21609b05a628e11ca7e846ce51fa9e82950b1e6058899314fd18325e574e51aa5f8174fd162384548950fa2945c942a08c79b32e660c9781e4409fa4bc53c1fc41b66c38aea828589783d11b36e4bcc1ad228c2c24f92f61cb99d66e8d98eb3061fa3046a92f58cb98b194f28c6e41cad3ac633c4d9068781fabf9932e643cc3b661ca0fe2f228d873f4eb8644db8813f56124aa78ae8c38a13f46e9d617e2de1ba609b33ac66ac60b1a161fc598e33f4758758e3494ac8f365d2336c0e53fcbb17e05a59d2046bc9186317e6e8b53246290d1ca0c397e1433752f1cce119e758b1997043a460fd5e4d7ac65cceb0759b35cc41a366d8398ff11b1b6cb96709b2c620cbf37c48c6486f8c935230e3adb31235dcb197e10d1a2608951b361c3ad7760c6bc3246e9af1be7f8bf4f46d85a8fd1fe5e56738d5f)
(br 151
(k 8 15 0x27a072ad23f4a29ba2fcdb0e51455e4c7841ac628c58c5195337d0f04f9ba2a4374cd08da9e59ca990f27a6fa260dd514a7844c6dd4327ab4817e409ba2a49ea8243cdf0b79ba083374df11e11e879ca858b98af96310d44c2c66ea16a09531630b19be8991b2bea794533c2fc21a628c916343cdf1c21461cc28658ca337c1ad1b08d97b21e6f9366e9fe28a10e9e94106e8db51459d5917727aaf8374df23660d4f20c4e48d85ed452b236d7329e51821a1a222c6b18325c728815a4df28a14626d7b50cfb0664c593657cc91ca37c57c6b4c50c506b0fe4c84c90257c4f8af952648a18410b19432543998a7f86d5069b758c399b66e8164324810ff176549ba2d4628b19ca46857cc90928d6224bf0410a9153264c928c28cc50c616337411e3597e6d9fa33ceb)
(k 9 19 0x182515630ec9ba35472a3662458cb7a4a2e2b082be9c9ba0fe244e50b1a82514a78514bf162564c107293928a5f95933c64858c12ab7b06a182c44aa863ed4517e504c50b499150c9cabe0b498a86941192ba82de51458cb79453754324a3ccc921a3945ca7a7583ed3903590b31466a862865854f30e59ca3075961272294868cd1ca9e94f282514bb04195f0a330657ceb06b2ce2ccbf095304dd0514952826e89f314928cf0a33343149c8cf27a334e507585197e2a4409ba3942eccd38479a367f8c3875cd9b5261c3ec7985c55d3fd6f236a089ead258c6bcb48b6ac634c3246e8d79fe72c6e44d87321a75a7aaf8b3ab215f375531931d61fc5c5630daafeb491b53c5a442ca0ade1465d41fc31ade7d8830a31d646cc99811820ff564c8ad2a786bcfb1ba25ce591b1221ba75abe23657d6750c30e674a19f69a9be07dac6b49771d61d65dc6e9a613532e6d8c19fe18219a9299358c3546698f2169cab23842ea60470a1a3f43747588f0b791b374db18742d3d06782f1a61c4dd0c589b3666d9fa27a75a72a98c799324636242cd2b0e21a46c698d51d6b8848c3f49eb66bf9932ea354b889558c5dc36d6319e3ac69abea08b68fd2161d6918d32360d530abf91b5a43267eac61be58c26cb19833f5351baa78166628a51624d4408a93f4608cf27a272152204699fa6e89e82ccc7ade9c97f2ea758b48dd2da314e15150f)
)
)
)
(br 179
(k 9 22 0x16d21657d7729e2a60832a6a598761452c69ca99fac98e1a6216f302574c3a1663ca995f236a78c78c78fb282798858de2f8798db44cdf17715f46ca796f11b27e6f8bb4bc29e648c598a3740435b920cc136c5886294f28c899be063c52c48b0a7eb1644cdb2cc32617d8b29e5d80dd2ccb9b1653cdb2fc1d44c90b1ba0d51ba6d9663445285987b2fce50db21657c1fa4d4af9b654c5850b53c2c25d50b5dc899c608314529e6aa162c412f1461ed930b98bec2868902c594f36cfb43c37c6989a9e614b2826f8859454bd131f621657c9292f53ccf0e19832e623c28ccf236366314ac8609b61fa42c9719b46c25c8599e79a7e38c11b514488cd29606f4fca590b28cdb0a31ba678374afa365f8236b98a3384bb11b0c5374678bf3941431fc4895f386a594538cff04fc8596f236b98ac91b3ccbf1460cb9e657c858a34fccf4bc0bb3fc4b8db2a644d4b0688c5079a964c5b134c42cbf05fa1a5092216129ea084b98729e7d8a1a9619eba853d970cf1f69aaba5189f95f1ba4bc17e9f9810dd5750b13530a1b92fc69b66799fa6f87286d88f17e708e31be0812e69c9a61a92f263cad8e1102326ac86e9fe9c8374629b63551b0fb4946f9535b42ec74c296514e9966cdb8e2b6698a294b34e71869a9e0b319a284548358a1372629b615b2da6d8df324a7aa61b66149f84fcdb17ef5b061dd36ce9b1e30a4fc17e3d85319237c970479b637c71902d986fa5e5dcfd033d4b4942d446a720c91aa599773f5350d30cf0678ff584b34fc989730971c23744099d0a34bc60a8a85869d4b30654cb99872624fd5f0a990b3942d442ce54f42bea593d4357543c87)
(br 187
(br 35
(k 8 17 0xe321644c42d6f0708d51593ac4c9e642c63c7d8ce8fb5643cd4b33d3f0599c63947089c94b14b69cb78628acada8d99e2ea4d49f0679c658d5f06e8e33252343c1a65cc5199e13f2fc4f8a31a62de34d8f3cc28d0b3bc0ac8e65bcf321e19258c678f32b244ceb2fc4f8479469787f8ef07592f0cd3cc7d96213f1f62eaaf9c642c798eb26a5a8688b51aa3cc6690d13e6099e0e51c63cc85852d0f4d4cf0e33bca30f30e513f2c673ce30ff3cc7b0e311e3f43f4f33ac25e758ef1c61fa1fa779e635867867ada3f438c79a1631e314ef28cbf04fc47a46718e51d61ca42ccf04aa4a3147d8c11ca46cff03d89f3fc3950b0fb33cef2ec216798eb1831e320cc589298a4d4859fe598b09390fd3cc9190b34c97)
(br 27
(k 8 17 0x16f0f31ca46c7d8eb0708eb0c38d64c4733cc1cc679f642cbf4fc06ccfb4fc7307319e3cceb22642cbf23627c3d86788f13e44cbb14697858c5f9f619e7283f90b11e27c5d8bf38c2fc2fccf16675a1e04fdb318a5bcc79e63ac878e32fc38c7993e18a519de146394758dd13938cb182be4f52f13e46ceb1fa1fe27cef0af96d26a928a313e46ce33242ec728758fb58c13e1f4c516a334728dd28c89852d5f26a3bce333c3f46e8950e325e20c519de0cf2ec719ca8585d87197e4bc26a718bb14642ccf3545146a90d0d51927e90b051a4a1c67e8c13bcf30fb2163ac4f8719e60dd23427cc52164d4ff2cc97)
(k 9 24 0x1fc859132de1c73523752316d34a14a5cce11aa2ba5cceb3cc858928cd23628c3ed590a352ccf4fc46cf19a330616638c14c358b315b2be71afe19b2be4d4a0b8e78c5f35e07b69cbf33c11e2cc519c6394204e142c2964e4e31d63952343c28c648385732fc2c644cbf146758549312e6798528629921f66e8859b31e66690d33d2f0e31c21d6978a309a8cd34c3d97313528ccf04fcb797e648a31a62963ed8f3cc2fd0b3bc14a28c6e80ef4f4b69922fc519c63ec75a4a0ef12a718fb1a23744f98246cff05f89f1de3f4eb09e8cd1927789e9d6374ff4bc0c94949c9c63f472a461391fa254e317619a28c629de13272a1611b0c1a7e4e45f94b48c439c61f63950b05da1e20d2f3540a5a1a6a9fa42c688ff07f89f146dc9853bc759e613f14b57c1a2608b54d4859c62ec3149a90b3ec0c54e4979a227c5290d3ac4e49791b1764d48584798a72872872aba5b46c451941296669de1aa42c869e6678a58fb21627c3f4ac90b3cc7589c8859351d6928324eb46c799fe5988d8a588d19a1825854f33c5f8d50649fa799232166992e07791e698fb23638c33aa28e3226564668c79ca0dd18a3350f0cd3bd390669de4357519d1132366e90d5843146690d3044fca789f9d63ec19a718a33bd2533c1d65f87591333c728c19de9787e84393529e3ac7da4a9180952fc97166718d30cd1ba678679ca1761f66787199277a160b51ca19e28ceb1de375390afb165b4688b321a4d4294649d63ec3ecef49419a518c91d6374418759668d84189f1de979fe07b38c17e2cce31ca8581f64b9c64f8d314b0688c117e87853c632164b9c610f56c599ca6780e6b99f6979aa0b818c384bf21c0872fd2f0fd28225d233ac0529768790e8586295f21a4d42fc629ca14a6e9fe07b1f69f94b0759fa42c971fe7987984189f14642c334f325cef10b2360c93cc9a9de698918ff0a324a758f32cc27)
)
)
(br 195
(br 35
(k 9 19 0x13618f0fb27d4f37cdb06d8e337d5f04089f0a557cdf42c918d39e610b37c898628c10c19b318cbf3ec7986d8f33ad2f0589ca18a2eceb1ba2fc6f836d1b13f23c2daa08dd37cb30df13e36cc990b38c5fd23125192334f33fc10638c699b30afa9e3acca8be366655b11f66d83f4668668eb1a2518a98d66da5e18a2fc5d8a342c19a508334db20c5f8e33fc3fc609e6778b794b23654c0825f94b09297e334a598a264314608bb07e9421fa928d52fcdb07d9b64f8398bf1e685a7e48c1f52167186e94b54cdf57c6b4609830b33066cd3f2e663c4f4ba98931ead862846cdd0dd2ec374d110d27a608c536c588a293521a6a8c954c4d438c5d8bf1f637d8327a5d50b1a723627a46c9c9c6af8644c19fa3ac71a468784fca7b0637c2fc6f99a1e637d4b0f31be0dd21e2ccc11c21d65f8e519a2ec450b31c653c9f2166d82a49193118a4d55b2825146cc5a94552d750a593938c9197f236af9fe0e32fe37c3190b0fd3ccbf11e19a3ac6293e0c11526d8b11e66982a4708a11326d90b1623cca33bc0da548d51e62840dd3ac730fd28a798798eb44cbf11b1e64f81fd8f19242ca34bc87)
(br 27
(k 8 17 0x3cc2f823627cfd36c3244c8db4946690e42c7185a5411e61e6a28478a09e646d5b06cc518f365cd788f36c23ceb1c69f86251b1e6a59fe1bb246246bf91b3fd5f0871252367fa9e0e6394374ff08713f12e7f8af93f384a99d616a3f44b9453cc08f1d46498a304798ca9b31e644cbf36d2f06899d4f412e28d5d372614c505fa7e4e4a58ce9314f4cd06f0c627c5f8870418a325cc51720db10e6499a09736cf30db38cfd0689fe384e53bc18238c598eb64c38cd98c98eb1dea98ff2be48c8f0fd2be26c7184d8bb3847da360e33247d8d51c242c18c859132fc4dafe2a63ec858ff4bd0f)
(br 19
(k 9 20 0x1af32e3cca286e99b3225d491ab657c32648c7991ea59fe14636cc789f02c4648cd37ca324a48cff53c42c306858f337c5da7e21614f42cdb1d63cc2964d854d69296a79be9785b44d9b642c7281fa3352f1766d86d9fe27c8582b11e418758a60a784313623cc936c85aa61b642c7d8b91ca344a30db0db28cdf0668fd36c5c8c13cc19a30a28cd38963ac4d9b63ccd33bc0b9324fd16a3144881927f8c63543fcf313e668e39ef15b29e7f8979d69297e04ba4a3344d9e60db29656cf313e42c3067d8698bf2268591b2a6a784c4859a6346a9abe6f8608bf16637429e6694514f2c2c186f8f317ea598a14b19a628bf1b419a284c51c234e4fc519bf3064f85f8b31c21cc450a30e62cd0b36c434514c50fb4d485aea57cff0eb153057c9b1f6b494b53c6247090b17cdf1e61453cc758798eb44cbf4bc2d437c708db1ba5d8a510b24629e56cdf1b61a2314bb091ab6479460960662f83b0a33ec2d43846f8fb53c5327c1d636d1321634e42cd32fc36c27a6d90b39456c729fe2b651423c64aa6758fb2cd0f09f0929824d81426d98a2e4a307e8cd0cd36cb90cd27c518a99623ccd303346b136798eb0f334cbf3bc87)
(br 11
(k 9 18 0x3f4df1d672cd317e38c8d821c5f33a314bf88f1c6096236438a5b1e09f3ec439831d69f87d93f1d6af9be0fd3245c8c112a10e1d49298a1925cc5a4ad9a6669de19a2bed883f46299237428c5d83b1c6328bf03e4f8504bf07a0c12a46f1140fe4f9f6879b603acc926262cef14b2628dabe26246c322a2ad2a78dd08d9ba10d374652d2324528b10f287aa604f9362ecdf17e3ec2ecef0319de1365f91336d2f0e3028c4fb62c98d98a32bebf9b62c5230e30b3176304db0970b9282374a537c0fb294df1465f8294df21e9785f8728cd294ef0409be11337d2f0df25e77992858a5857cb095b4f49a86e8c94fc16629e5192ea086249a9462454b37c1be23d3f0bf246af8624b695f4f55b0db21ea793549411e718ef1ca374296668dd17e51a723261bec18398b36cc57c114dd24a33464c51887314db46c5cc6f842ca50c92164192e979fe21621c6683ec6691336ca9898a166f842c7d91337c6da5e1be33428a698c4b624d4d98fb36c515830a51465d50b07193eaf92f43cd5)
(br 67
(k 9 19 0x1a63acad8e326a26a4f4edaa652c46cb988f10d14b12e9286299a7986ccad94b3ccdf026cf32fd830bf1e68595f2469f82949a84fcfb22646cdb1312b6af95337d4f0731d60c911e758f32cc3cca31c637c3946f97621a3343127290d10d1767096d19a0a119a8d9ba22852d0d1ba4f9350bf1ba859b61b62fcc18cd0bf19a60ca59e62366086090d5841e6a58cd0d660cdf06da7e9298a0b552ca2aea0c533a4c41597636cc185fa3626d5f3fc2da6693f2e61d63f43f56f5140f26d92356c5e4869311b344cc18cd53c1e55311b054cfbae22449e99136cfd02f9b62c41e4bf1fe728562ea5fcd693f77438c27e6e96926a514a085f8bb19a3c9b615b0f24e48f0c49ba3951b1be7f8b11142c46a8e50b30813666248f15b14f7dd7f0fd1523149a9892e6519b62d2504989be0dd2de7e98127e304b0871a721ca6f93227a584a295b5d5b10d317e42c1ba5f852976434669b63062fc8998a70834c85a9e5d49e9733067d8988719912ea60ca9a362b653ce39be27a26d7f57d0f19d092aba35a495b930a628609b10f35a41be98a7a66826d5319a02128c5f89f3145c8699620c504536d3f3ccfd0a99c238c5f8d3394ef10f10f44c798858609453cc8997e1cc27e374898f32fceb0f31531e66f93e10f192a98a78dd52c9f90b28c5cc518a7aa644c2be52a162a627e54ce12be758315830e15ccff2ed2f)
(k 8 17 0xc787d93e6d871abe1bc08d94a37c62a9e26c259b69f85bc1ba3ed83226a786d8a557cdf42c918ad9a73cc0c912d4f2960fb3546486f1e65c87d86698a57cb1182216085b162f91324a6d89f1e65fa5e0c9172294718b11820c55046e9666f85753d1461c637d3f4942fe718e51ba13552ca34e41d665c7d89f3143756d2be8d8c99fb2166cc52c9f8a2a9ec1885ae6978b68b5192334f33fc2ba35a495b930a6283253f2a64e4a5898a7a27ccd0528229620ce98b12c5d99528411e418432944d9922fc5c436859314db0a78bf3246286689625e2fceb27c6144d9e67e812cff394ef)
)
)
)
)
)
(br 203
(br 35
(k 9 16 0x7e8a589730454ca098a1d61cc6d9620b6953374668d51ca8d89a90b1d69287d88994b2b236d9b11b0db30446d7163c25c29458ad2245b30cf11b52c668db57ca98608a542cdf53c09125cc11522c43ec56cf321651858d8f2cc28c588c136251416aea95f2d25eccd0668a312e8d9231e6c88b98b310628c7192315d3cd4b0918fb5fc9c8e3326ac86d9d667828c6f90e0fb37d4f1d64fa7e05892e6f85aa160df44c41a36182324679f621a10e56ca994b2826f9e6054c9b1463ecc921c7987d99e7586f8eb1621be3cca29826da5e06ea7a8d939054992334589630e620c3aea08fb2ccdf12307f0eb2cc873cc53c599c60f23343448315926c5999e2d209f9664b9be2b679859a361ba4d4a79d6514db04b93620c3ccdb4bcff0649be1323344d9b63ec7583ad0d27a0df3147199a1be38cfd2c421a688831423347e94a04d8a136c6eac65cc9186888b38cc10859c63fc978eb2d436638cb195b63c46c649393fc2963547e9b65bc9f0fd1c69190b2cd0f)
(br 27
(k 8 19 0x1d628cdf25e3f44a819d0fe3acfb37c678ef28c2961b6919464786f8679231fe3bc6d9464f84bc6794b28c6d87993e4d98a13623c7194a246374cd03247e94a1b4df1fe38c9183344fd0d1aa29569152244a299e5c87186f2e648cc114f24639442c7d86313f0ecdf0c910633cff0db3363fc859de12f1e620c479b637c22c798fb27c4d98219a4349e94a0518d51f638c870de1824bc468a342c26cf337c294ff0798eb434b688688b1e63bccd33cb925c43c38c43d13089a7246c979ba1c63cc4399a6796a2c60c795934e4d49e9be46cdb2168785bc718c11b63ccc90f3234ff0cd1b628c7296310d18a2366e8ba8c53ac46ce51b67f8e321cb3)
(br 19
(k 8 17 0x28c75a5e1463acf306e92e8d84341f623c874fc4349c9413fcf304d489ada5744949788736cc514a1e6869d614b28c6d88b1633ec4d9c225e12e6a91b374246628a5394cf0ff1f61ca0c553cfd14a324608b18b114a7d9b644c3146492519e75a1e092853d693347e9b604198a649d62e497064a4a3ec5c9360e63ac9f0758e119a508a58d13ec5c94610b28d0f3bc162729250cd1422c40a352d251ca6789f08dabe5bc7e9b63ccef21e6983745bcfb3ac46cdb1392463f485a1e33cb3)
(br 75
(k 9 18 0xe508f36d1b10b494324ac8a50eb146c783ac898fb2c4db11b3043049f0d51b6a98678db0cf3ac4fabe226564af8a5182859be3cc13d282564df42c1ba678a33ec9184d9e61e61463ec798831826f9b614f2be679c61e617cb19661be246a784b0be4fa7e0c908b1462050b29646cdf1ca0519aa33cdf3ec3eca08cf3cc27c6e8cf1f67587586f85f2c4528a2891304db4bc78c1824d8490ad8430feb496612f53cb190b1f65189137c3740f35bcc91f6599d62c625eb98978648431f6519623cc3446e8c914546cb30598df1fc79891304db0b494622c918f30c126c6e8fb0a31be3cc8333c0df344609f618b1f6645432726e9231392ea36d5f38cff0c51360d3ac64d4a79b642c4bcb188b30423c9788b226589be13527a31e2964f86f3f4db2cc304418b303353d2cc609be7f81be674db13226cc505891b3fc859667283146087d14a7f83041584f36c9b1aa7d86f83f91b17f57c7e9b614636c9a95f3fc3fc4fa4614630459a16718728b502c4db53c97939314eb15b16a1be374668a51822c4830a58cd112244b5162718564eb1827d8608a526ccf43c34416d284989626689514f10e18537c458831e623cc91f61361a6799727e86790b3945b49a92f0872ea4bcc9216064a8a758259b353c439b61464bcff3141b63fcc50a11624f4cd304ef)
(k 8 16 0xa312f44c19e57c4da1652c2051b37c4bc4d4708a513e8584bc8b05a9165143fac648ccf3ec08f37cb9946060ad228cdf26c4f9fe05aa7e458a32363fc27ea58fb1366f9e612f3ec4fc9182c53f3ecaf92f33ceb07989b1f6678a58fb27c3f4668fb28cef1231f63cc2965189f13619e7d9be13e28ca786f0c519e7d9de0df1e67d8dd3fcdb0a31160a599e54c85abe6f827cdf0fe58c519fe192779c61b30fe54c6d96f46c296c78db2a642c26c3f4fb216af8859c311b57c7eade6f86689f1fa2b63ac7e9b62c4394cf1533ccef34c3346d8a31ca0649d63cc5181f76c564208db2ea314bf8de48c11b3ac798db4fcfb3fcb3)
)
)
)
)
(k 9 22 0x1fa50c5f8628a29f6374af89c91b29e3349290d09fa9619a3254f0c9162a29fa0fe2ec514b107d9464f98a0fd14623cb318a3049b1391825fd3513f2c6afa1e26a083614b7a9656c4f4adabe4fcdf066a9e5bcaf8d32e61a27d9de6d85b46d8df1933eec795f43c1fa236a2a1e34d4f0758c113927ac2a1e2b64c4d32e677aa615f37c27c4397e44c46ca29733bc1ba334c5087b2631656d732a63acfd1732b654d5f1733bcdb4bc24ab18e32a611b3ac6e8e51beb78a29395fc46c7d9412c230492a9e1ca2d44c50f1393ad5f06f9f646c57ca79c69f853caf9be3ec75a5e2ea3949792514a334ef33c26a0b352c2cc6ea8a5bc9f9fa87858c979750b35bc17a1e56cdf19e34c4fc2f81c55f17f2729a8a99393f50f38c2fca183f4b68c118a5bd0f13f37c979b621e5149799e7d9aa2c650cb7828ac18e331658d4f2a6878a796f286cd82e4678ef28634cc91ca332614a55044fc9889893d5b4ce98b57c21e58d2f1a657c5bcef5cd0b06796f1be32656ca1a963ad2f05a87f29638aa090e26d3f3cc51427aac94f28a3cd6f16f28a9f8c892558ca18868e51756cc1726f93942c4e56d1de3cca1a8210b1be28a59ade38c53d3f17525e5fcc8ac68783246f98a13d624a314f27e765631c614f37d351e6146a1a962363ea674609455bcb1875a8643ca586286da163cca18ef4bd7309f8a59c626cdf19d1829c9251255cc8d94357cff)
)
)
)
)
)
)
)
(br 199
(br 110
(br 175
(k 8 18 0x16338c4d8eb0e333c7f8df0b51fa3acb98d31be5f843cd5054d4b27ac49be0298e337d635fc2ac7092316d3546d9fa1f63fd390669be2d4d3a8653812e5a8ab46c9c846c9e91319ab48fd1d66f8b18df2721b68d9fe19e36c2f8e317f29d0f65c3fc8787597b21e1aa44c5fb126f86246a9be1be879fa09769d390db17e4fc7fa36c389f88d8bf1fa36cc19391393129f87d9394f56306fa624e475aa60729b67589f96aa189f98328636c3fc9fa7a71837ccf19a272878eb0be69858cc3a826248793d11b53cb0a265b848ca197652c8d9690ea9fa1aa3844d91a27250c4d8cd2965ece52d23169e9a644c4f469a1e28634d0b0d8ac660c8993d2b650c14ab488d52cdf0bf27248ca18b709b37cff13d21e5ece345c064b626247f9be2d443cc49aa0c937c409fa50c17687a363766ccd8b0e28646d9952c2d452cc3a1e33c7d8ff4e567)
(br 98
(br 112
(k 6 10 0x19a678eb0bb0bb16e538c2989236519b61b63683688b1368b89f09794f46c8785197e07228c649b602b9f61ac8996e1465f85b94e7592a1b633c29643cdb0a72fc679460b73ec8991731227cbb1433ad0d)
(br 102
(k 6 10 0x598b73948699e12e7f8868ff0fd2dc5d8a72d26d89504f8953fcc10cc931352ea84bcdb19e868678b219e3fc4f8a2254a1)
(br 117
(k 6 10 0x950a71435bc4a8f22842dc8d8358a71d427e43c872841d4c110f0f65485bcb712e53c538bf264db04ba5e12f28250cb33fc1464b887aee5f8cb88b37c1ac2dec1843c97937118a994f44cc292a2de1fcb32dcc9)
(k 9 23 0x23603c9aa598531367ea1e12e9794f05b8751361b4879ca8b9b644c25c519ad0573950b06b0630d64347911b2a44348733c50c0f23f48722e2cc14e2e8da074d506d1ca2a44fa161d5236a5835ace6785d89f021eb6a6246c872a4d686d32445d5937c1b62343d8571563244f8b70b3132324874bc6781b4df1563242a4db15933d3f0648db17333d4b0db2969fa1e10f14ea595916e5058b0a5a1e29c67aee19e2a6878b758c21c648cf07f2dd4f3ec16e29658cdb2269782964e48736c5b94543c21e72a2e152394bf08d9393946a99e0b58b722e13cd515933d0d0da16e1c4e50c92a42de5b9666f86e0b315629c09b3f51725e16e879ca21e25c0f21fd0f21ca336c5f8bb05190d02b9321749b394cf019d0d2cc45829ccf2162cce50da6f86a8e205b9be43c6d93660817e3fe8790e6d8df0df23644c434b393921ccf2a441046cdb1e460828cdb09f19e13e6f9521b633c6f9423045d0a19b628c6f88696e1d4248590e214646c174b71e4391590df06f936608791745106d0e509b1465b8f21562dcc12341fc4d8a18cf1f62dc5489b28c0ae11ca916e6f9920a593f36cb086da36518e5152304978234b31565f87d9be1b84d8db0592343ecb48558b72343a98210e33c6f89f156548827f8878898fb09f14e4d815ca9324859170872dcdf08b8b726c518ad88b88752ca2a1e46cdb08b9be36c8790b34c14e6f91b2722364e46aa2e2dc0ce25c7da9e1b32daf393943c8733c0a716ec2828c99182284284751924d9b616e6f88794f34c05d15c8733c7f04d8fb2c62ccdf0978c152cb191b36c296518b32c21b68d99e7f8960fb354648664a32e233c990fd06f0ae6f845c5183f94e6d84e498b7a678bb1562d45d1451fa15c2ac4d8ba6495214e3ec64971152368362f493f1fe43cd68b53ec9508788b90f36c52c9c99e37c993947d)
)
)
)
(br 109
(br 141
(k 7 17 0x176a284b8b754ca78ab08796e898c8827e8789761c69ba665c4fccb87f1c65b8cf0fd06b32e1fc8996e97858ca59fa8b81fca912e7f9660c3b4a9f8548c1ae62d260d912fea284b99722e6cd4b6743fc37a5489914a5f853c5f8e33f46992e1cb2d25cd452de584a796ec582965b49c8c9a8a8790e2dc38438d4b2fc9791329e1662fcff59c45c334338c13fd43)
(br 161
(k 5 10 0xb727e3ec7594b4bcb382c6518eb65c25cc10ce29cb39fe1fa52c53d9313d51517)
(k 9 22 0x37654cb984094225c558a58971ee10e87976087284d302cc7b1364094f27e25cc90a594512e8797f29e4fc6497e17e3665d8ac95b0394ff0cd26c974fc564f70669fa2a54b1760caa8a52c97152759661ca2ec17f32a599fa7b8d894e25c34e62d4b27ec4ac60b49892da5992e1f6176598d119a7b8a754c89a5e0549fa7b83dcb325c1671fc52c971d67e97e34c679321452c652cb303e90e5d81bd632ce7b94f0f71569f8a70ff27e52ce995b2162ecc38ab0649662ecf70bb29c43d674bca30bb21e16d62cb3a8a1d6564a9ade4fcb189907590b5159d0b309797f5056312f2c64fd4f081136a29fa0b4a9e9790f27ec496e1456a4c88d29e15a469459d0b32ed883fcb334644d9d07b9462ed7314f2de4fd8913f14516361cf70f745c8785bd3d27ec48bf0f7316b99fab589f9592a653c132878ff2d2174b9a8a0a125c758f71f61f628a564ff296434b30b72daa9a5e60828a7b853ca2b4a5b4c49461f638cc12dc4fca2a1614e0a2843ade52cb31564c81f46d3245b92e14a25c869762961ec51b127e85f90f09617c609a66a871c4bb0e2dc53812f3dd732b65ada51736c4718669b30fac39236bc42cc385b4a319e394d99596959d0fd146324609f61d51d66ccc594f22e0f65f8a33f460851828c75b4ac4a5ea58d78eb2463ec518c48a31c2a5b021a51fa35497a962e63ecc99234fc434d6a82b7ac20368cd1a2519451d6b69530509762ac598991aa2fcfd0eb146698708152165b50bacc99d19a614fd045c7bb327ea7a0a5c1ace95927ad28a08d29a9584ac9855b57305d0ff1c2326604d2ab256ca9a1e1673dc7fa8a03b0ae5b83fd7f2a67b9d6358e996f14e33c59cf70d4adec283d9530c114c0eb43c67917316d39935cc2cc33bb630a5cd2f146a58a59d3316b18d78c2b3a9f8b38ff27e33ac3ab61fe3ad6d62539)
)
)
(br 197
(k 9 21 0x16b16e3ad450acad69c923145272a98918e152c21e9c84e563504246c19591c6a1827cc112e50c2fd77236a59fe28252c2c65bc9ca8a14e46c4ba9629658cb4aa68799e28616b514a98a98fd52d0f145163504a194b5bcdf0a98a98505c758ccb91b1435ec0ff504a296650d6f2dca59be0c1b4a6fb4e0a194b3fc69ca1a166f94e2debb85b9760b797b4e4b4ab21fea59533ec28626cd3992163504a18a99592866496e19c35e17c54cfb16f2fcb7384eb4bc30664497ac632ea2833d9752c8d814e60cff19ea5945282d38a08b195932246d69169322a296e2d2376a5aeea788d8b990b2267085656f296169262a29591691faa5ac60a5514a094b44c52d4337c50ca586f8a09692265b8d517c1aa538bb17e2dce10a084f37c9c83690d12a6a8259c23449b34c37c4d94317e48c504a19667f8644a7a8a5ec9e94338d1703fd3928a46d4b0598d36f4918cea8a584cc9595bc0e11fa46dbd3ce6154b322c0ace33a43cc28d79a56b4624b985734e3fc34e3387b1be1669791a3ec34a4e4d51be67a961813329c8608fd52d3d2622de1634bc7eb225c4ac8b79771b75ac30653853166978664d4a7267ae60e12349e8cf52d4519b3226649794519958d53097a961bc5194553cf7)
(br 76
(k 8 20 0x434f70b30fe0c6294f72fc71830e5bca78de06f60d7312e28a564a9a1e5b8b782ccb712e97897a3616e7e89f2fc136548bf14614134a61c8109b27c5487d2dc1ac972ce6f82b82cd2f14653cb1898a1e5b9f629e52c9f84fa1e718978b701ac810533f4468a91c65989521c528332b68d637c7d3dcc91412d6234719a61ee17e204759fa50d230d30f74fca994f07bac644c27c8b90f26c136ac91a22e698a294f16f5049f96e0fa16e4d9926f87949894543c2a687a262fcb994b17712e2dcfb46c2a41366985f89b1665482fc87b6228d8912e7b8e54e4cf0b306790e5182ca8a5ec33c6f8f729c14e6f83045188b2fcf716a4d87b84b91b38c25c25cb32d6324df3f41926fa860a70d63685911717e4a87b89f12a45c9b246699aa06f94644cb712e0632866f9823545a81b1504a330e294d99134c4b397e2cc05f4fcb1b0e28a8b99b2462c6879c607196e59c899be1be6a99e34d0b)
(br 43
(k 8 16 0x37c7b8e10ff07da363548599e34c384f71d64bcb51171ee3543546fa1a1a621cb783759c205312fc10e51874c678fa254ab0972ce3dcbf32443c28ccf22e1ee45c5388b8d538c2ec354ab14e3348b9be0df2ec918a31c629ccf0e32465f90e0519f648c5ba7e0e361c9fad2514a5866959296538719232fd4f1231aa2fc5b85b8974bc2ec538b737c8b85dc3f90e45ca799e2f8718326679831f6519431c65b86f8cf23609528c7d8519c65b9922364e49790d1c65f9fe12f2fc344518bf14e5d85ccbf1be5b817304a2f96e2f650cbb10e4a8a50b725e5f82dd2f1f4c90c948ceb0708d521c33c6a8ab45c7b8eb34db7)
(br 54
(k 9 20 0xa1334df17e34c3e81941664d8bf1161d47187d2acc10b38b3234a185f8e35b49c99a344ff0a116328a69ca993d3124fcb305fb3a0ff22e19c812cc52cfb46c3ed610548ba0922aca34e4cf0b32e63dc2fc6796a25c4a84385f12a26c4f98214e25c5f8cf13e449aa08728c4d86795616a4f8679521460d32a44f8a359c3f48ba1a5f9c213e2ac718cf0758fd2cc4bc9897e33c9707190e2ac7d8ff19ebb864d452965bc67ace0cd0fabd82d6a095328a598df17e7e8979c27b9920b314e1be8590d08d0ca408a13346987d021ca19fe5dc3e8372a6236719662ac25cdf0558fd21cbf0b68409fa439ee6485984111232429c5f0fa21c2cc4b887145296ce8fb46c2a43dca34e4cf0f719e18250c698fd21c2d46f8698df17e518a719e2f9aa03e90e518678d32ac38c698b51465f9c2db81426687d37c3341825589737c7d81f4439562d4519c63acff09796b1464e48d9fe5f8d11a614228c1172ac7d98937cb317e2d4b08598fb46ccf0df17e25c1f66f84d9ee1ee5f89f30429c4b8bf19e27c893543fc3545499e3ac6991712f22e5f9c21661be25c558e30fb33d9707f92e33d770df12eb382cc6f8bf3f4cb96f2f64c4f732410b2cc2cc8121a284cd1a61f405f2cc688a91f66f91b33c28c538cf0fd1a61c4870f719e0e47e8fa6a8718df0872fc67858ca78eb3ec989ee6481f41b8871a65585197e70b6f0785f8e988121a284cd1a61f419a598668a29028d8248ab4e4cf02546f07248cc13541f650cb51521465f9c20e317e7f8a321e25c284549be1522cccf0b30fa7b9920bf26c3e8608e9874c37c9b2acc12345b48112f27246cbf3fc34c7f8a9051ace434bf38416614b28a7fb3a3ed1b08d966624df33c1a62cc6fab26a8a18e31be17e4b8978ff5dc52cb7ace1452cc6f8bf163614f711b33cc978df9)
(k 7 14 0x330d622cb713107f8b217cb320470889038c514a78e33fcbf2dc8587b8a71022fc0f61bc5f88128cb73841b316e8797b02dd9d6449ea8a8d89e8870fa3dc409be1452967fa726795216e42c7087185b9c26692a1462fca19390812163ec0cca912a2ec234a30a92867196e04391a6f99e688b490d30a2a438c2ac17c75952468752dcc108585cc7b9460a333c970a73848d34422e5b90f216384384f7254d5)
)
)
)
)
)
)
)
(br 134
(br 160
(k 8 17 0x28648cc296116e5a5170b72be6eca793f3ec584a18c50b31692c629d310d622e57cceb0e25c4fcb705c53158c6955b30a4fd6d354df0ab2b61ad376668b79631729e96715f1172d6b1a266f8fb33c0b7162979430ad96650cb19672966f98a16e16658c559be50ccd0b18a319a2845c95f18a6f8fb33cff04bd852ce5cdd530e14a0d345cfd18343c4bcbfab62da5accf05cd1717e7ea46b182ced496d64cc2ade19d3346a84b91734a755cb16b33af08ea8b75cd6936c1be61c26d6d1fa2dcd50fd1661aadb8b73343f458ccf1666982dca530a33cdb3dc36c7f82645b98a29561286099314fd3ac29c14e509b63ecc585198a1e158cbd93f1675ac4fd610ff1f636c2ad134bc5b852a863586c45dd6b1d628ca185d8bf4bc7eac6da82ecff16927e5b8db2263ac6987f8b71a68b8cf5cce1)
(br 180
(k 7 17 0x24a60c0c534a5f95f3263f5ad1b618764cb1a5e44d4f13f56c097102d699933a9fab234c5ec7e8d31312ea1e562d891faaf8f30ceb2e5ed594f436c798ff07992f25c1aa4bc971c28788792f1c240b2e5cc34c608bd9e657c7087985f9731e670a5e0bf13cfd45c37e65d733961fe40aeea5861cb78c59b752d2f19e43d53)
(br 200
(k 7 14 0x2de6143f56325e4c43552354c5bc9aab256c3ac9892350c61c3fd230ff1e6d786dc9756cbb86c487aee48db50ce9b15dd730f721e08b90f3346a9fa38469ab61a636cb190f3662fc7fa46f68698ff09f1ee3fceb072a2e3fd2326c25eb1834c6a9fa4d4548ad9c2d883f4b08a9394154e16058552c2466a8cf1b32e650c66cac95b43c7986a8a92863fc394e10e1152c2a961fe35467a46db87f8cf0ab43c33cb757d3f)
(k 9 20 0xba89515f0fb18a34caf8fd53c4bd432ea1f630433a966a8669022fe224679c21823fc79a7a1fa5bc9f8294668799c65589b13d3fc708550bf2054b060a2e296a78f719e4f4d30f314b38c758ff19e9184bd611611faa595b2ea604b89892622ea9a837cc099a304294d14f50f14419e9f9130798c3a5e3dcaca7e54cfb0a317e44cb391748c22e3dd4f2866982fcad9831ee564afa7e4d50f0b0a7e4bc9899d33225e2dc6f8d350cacade0f31622ecd11aa12e0a42898a3045c8878d51d6728604edaf2794d69d92c256425e50cd9b62cc99d7b418a3fd811aa6c4d699d81c37c7b8e50248e51ee7d91322e48cd51173849b1171c240a9629e4bc7b9130ce9992c2c595f082a5814b25cb9982b082c8a58f725c53cc5b322862e48176498b5a07198267843cdf3fc7b8689e60d33cc7f8cf2e53d6946b42e625e9fb26d48369312c6d895f0250a1bb2584afb5a4f5a51a51721621449898ac08d69b133a2be50c9e8e16956f8248d052b525b4394f6b026b4989b133a1f15c4354519636a4c086682dca31fa6a91225e33412e6a8e11b63342dca319d3ada90bf2f633c5c8cd6042be6a8cd5c4a50fb4c5a51e417358ca597b3f450c9e97314357c878978f352da50288c51c2305250afa7e66dc51fa6a4079295c527a3f5a50aa15f4fcf29a54c58113f2de67456ca19130c14f5a5624ba87e85bcfb0eb57c9f92350cad8bd8cd4f45b46292333661cafa9e182184668304db19a3849b0e597312e3dceb7b54b6643ba6b4b6a4a765591732f613f3845c8c56943147e9ed35269581262764ac975824a1)
)
)
)
(br 158
(k 9 20 0x8785f9bd5a428c468a9324614c107550f2f67789291b17e21e7f8c39de15cb59c63dc62ca19c336257c22e2dc7f9e64bc2ccfb9be16e77ad21de52caf877ad2225a504b8ef2366f8d31ee36d410c928212525e3cdcb2e6b49b11143bc38cff1ee4ab3205b8db6dc12ace94317ecc9de3327190215f37c7785888134c2c6af84b8df1c62ee779a6b48858f30b33161be3fcd292f1deb4a1e468779911ee3fc1fea59593ccbf344cd0c94d42ac45830a8bb222ccb48a937c2fcef1c606145f13614b30e4d97e4b82acb389b17e1c717c9743c8713f30a7b9b608f136698bf3bc5b8438cc9364d44f8e38bf13650cef37cc909f8f711b1ee3bcbba825a45a49fabecc99a7e816eaf97e34c0921142e8951125f86747d9622dcd343c27e6d9fa1a63ec1315d4b79be9a9891fa03885a1f4cf0951126685985297e34cd1059a1e4cb4a288699430bf92f2eacb86fabe879350496947e8f20fb57c3ec988ef1fe42d971131a68b8afb0e19e10e45c5c9a63bd1b11b1f662c0de2e44d8c64fc69abe5b85d95b17e3bd2f02ccd30892fcdb1172dc858b93f56907f91712e22e5f8fb21e6d86bcef15610f1462a8ab2c43087e4b104c4df1b6d29565c8790a52fccd0a1a2e3ec858ef2b621e599a617e3bc1f4d28df19a2c42628d8df2a4ab0b32362ed5b33d4139411a2cc7f8cf52c312438974fc1914d54b3dc1133ccf719e2867f826ac890b3445d4c896d32462cc10c946c7ea1e16e16e6489f9823dcfb087a1624a25ccf1633fcb38b722eaf8ad8f32963048d97b22e1feaf8fd5a4e31252362be50c89a2e3dc5dc5f89b1823dcf334cb5)
(br 102
(k 9 22 0x1022e4cf16656d4b15b57c3cd231632966089195f0f352d7b0778f352c919461a63bc204688ef52c978c08e118a9fa1e29634c36e6bcc395f4fca59c629e52cf70c382c9163024a8816b42b6d49a2664e12d420427c598950e3204b52e23c83850f2960f317424657cc3ada234708da2558133a5e452c918798d3246bdb32067b5a664e12d4a114b35a53c608bc94f14f4fdbd2ea2964bc708bca7e3bc6a46081d255d514b0c10aed88b52f6cc8529b52ea6c4a7ae26481af6b4ce99e28c33d7752c52c918b096d43c43c25ce31beafa7ec889f95f2b254c18b54ddd1993226882c4ef19e53868aeea58ad821ecb9773454b6756907d1923844d8bf0284c516e1d45283dcb3332649b6286296b48b4b327787b86db5a50ce311b36a5dc36c69b32708b204f30e1369cb3a322b688b879a4609b284db0ab325ad08d08d1c22259914b325b50288c96b4629691d40a59e636c70b5a27e36c70b229282ac5884d9b6384a15b432858d6d2a652c329921464fd410a714226ca98f317262baa3686294303686702a2085a4c514a3c8650559363dcc936c2861622dcc515f674b692e6d4df0db286718a094b2ee56ca19deb881613325a4c936c209663bc36c2093630e5fcca8de8af9236656d3ca1236652528414238c4d9762d4650b69de3dc719722da2342cc591de2d242ce311e13638c651692e571204fd0b317e2e44d9990f31eeb98648aa1b61165b45997e0b12245c8c925d0882fd9946c1662fcc90ca234a0baa3689f95f2865a45b8664de9a52be9f836ac6b68a5b6ab89aa4c416e3d8a592328c48c7f1ad2b252c98a1e1562dc5289b0a72c4878a594338445c5390f08216e68852c918825883a21e0d348c879620ff52c879c26291a0e12543e86c59d2359113124634c44891b7a33a52ca9991262878f226231437ca593167401b52c89b3a97ad2076491b524c45d314c89bd504e5)
(br 182
(k 9 19 0x9c84135ab9a0934a182b88785875e434d9928202dd734fcde8b9ab622ebb97e2ee56cd3087a724fcc8b122041c23ad452860cc9812de4b8660ab1422fdd33bcb5825ca1166408da0eb3aa32653d712f26654502cc50946a09231f69fb7a6487995f0515ad1b4409a63160eb3bcb58811b4c92e42a458848ca90c9664b8b7a0979de758a21623cc6d8351a92e2a0843c97141141514ef2d6648da6289fb0a7e850c892365e4de864867136369391930f71a619e4c50f6454514f25e27e7d8f71911b4a987b8d35159907d1bd13236c1d1bd3f45146a4daa822d461cccb2236ae20df4fd850f7179322879a26a9591391cb2e6708778b19873ec352a29632a6878a18f31ee38d2313916750d5f7842e6d49bd19b27258ca28a2b0e5ccafbc26a85bdc533a16b2e6a296f354c93229a84fcc09dd37ad68b10b7ace9a8a909cace4bc8d13937aac8708db1523c821ef095b4e4a194f1ee2ce824718f748c2c2624d48f77849cae62c253d8716757cb5091b322a4408708c52d4fd1991822347ea091e16f4c914f14329eb18df15f16a344cc94f61cb798164525)
(br 62
(k 8 15 0x1524bc5a852cb989916a5988f3dc4d84b8a937c15626cdf1765dc5b8759733dcef09b3842d4648799731eed684c9232ee56c43c648fb16a2ec5b8df2cd351fd052ad2599410b33246d0a5a1e14b43c649b537c324f35c416937c29e9796e7d859a1e0432e45d8b738ce535406f94a598910e3122224b73541b4918fb0f2588a91c228412e2edd3054ba65984b9425ac2ac54936649b616e0b23244c8b136c2d2164db3545a4df0779623ac1de4b8eb166648d69995a46d0ef34a1b45a952394c5)
(br 126
(br 194
(k 7 18 0x3cc65d531ad16ab1ad23b26a458cecbda312f29670708b9167325ed1b33364b8b3a366b41927d9de1f61926db6a1671b472b52c08d7c0a1925ccb382e5af0eb12e7d8d9acef6b620325251c66f83cca99927790f65c64d175a54b12f31236e57cd7b0e29e58c6bd892e6324d6b620a73de6ed892365cc4b8b991b61c644af96f2dd694fc30e4954b3629a939)
(br 98
(k 8 17 0x5f96653dad0751ed1746483a85e4f8936508711221d64c815343c9b1d64b967325ad36c2dc17e7595b36c8b8f33bc36c0439d66d8f36b4ef21e6982e8b99a536ad69aa0591e41e4510a58eb1be3cb7a12f296cead2b884d8911720d4053922589b642c1be489aa5c5410b95a401b0861de58ba6174870559de5c96b3246d0758ad93f1d6b998936c1d66d9de0eb25e52cef1664fcdf2a422e2dc4c8f210b1b6b0845d6366413237c8789b1d3132488710911b4db6a54119d5a4e5)
(br 146
(k 6 12 0x3225499926a5f8a596f33226a5e4ad89729ec384b95f14b1d67790f65c3ad770bf29e4bd6714f0f34fcb73241a642caf9be2d43625c4df17e2cc699925a4b9)
(br 50
(k 7 11 0x26a2043c853cbf3fa3c22a65bd914d41645dae26a85fcbf11a204a906f26a34c4089a859354b5077971152798918fb354b90810779671426d4871eec885f8f26486a8b51671ee648468c91de548b90698da89b32599205e5)
(k 9 22 0x3526d96217e37c69b220b20d49991a6588fb322728591ed5c5411126a86a8a097e1d6699c20b1112698d52e4059295911522e5a50e11be2c44c8449a61a65c8f21ad2e26a8eb059384b50de9f61b43bc25cb716412f2e4239ee43cb30e21725dcb59232965f89187935a4d9921230f695b694589692725f9b61412d256c9c8e529622e9a8a5b125f9c21171be448eb0a59692249c9ca264d309b05f8b22241d0234596445a4792945dca295b27e694a088f2443da728a59430741b5412c436c7297610f514d29692be0b2a096e6a8e993515237a1b4599020408053dc8785b9aa598b210e3dc2f8294f72cc710a19d61d62dd733bc2dc17ded10e1916649aad65f8e991e0549b662c1d1411665a49f96e4d992ce8708b90e11d66980449a6234b1644b90bf3846d1a719135a1be369721c41f6759232fc2fc699666482dcc91e634c6f4bdaee48d8b0e1029cbf11e588699c2205410bf0b25c4408f213f1d65f9521c234c5db4a08709728a7b9661d65f9926d85049c97e22e69854a6a0dad68810698be5dcc58408ef16e3dc9a8369352d67b5911431def48a90778be21c0df27e2dcb11ee2ed9917338eb4902d69420971462f88719926ab597e0812d67b8b71a643cb33242fc27eb49622443da5f95272b3a1a89781de204c94bc324db52cb9838469a8a53c1e6698e31ca3554b5dc58c3cc6d90f1eea594317153d2303ece11aadb8990790fb3846a9b69f8af8a591b102bb869a862be52c9a8d356c0815143514ab48b9836c75ae60ef21e2f99134ca10a61c43ac7b8f31a643cb311e0d6969284599022fd4b0971bea185b8db1ee25c284df4fc184a587116e4bc9b32448c079694b493936c28ce12fc2d2a5935272699ca1f6324a19aacebfa13f28a1048d0ef6b457cd69c23da54828acc9b52825486990234e16e1990a3514b1176408a9284da836c971de5f80aa7b8bf36c43cd32ccc90c92d42a4b90d5e5)
)
)
)
)
(k 8 22 0x38c5d8b710f34c708f705999236825e7c5691a6758699aa38433c0eb44226d4b664665a97847850f0df0eb664f89a95046b47096b5a43cc4d891282324709aa3698a097b5a34ceb0e31a62ec5b8f7355e91590acb16b49730da0a32dc5cc708ef43c22c3fd0f2b2a58a5959694698136b98518dad68f88292c4c9314d108a2045484c468ad65cc2ce45cf352c52cb7a861b15140f318959ca1b7aa582b6798cf35226c75a9643d450a59d63bd39784c54d42445190f0e112e2446f84b8df3454529448c05fa5ef0ac248c4c55f4fc9a8979232be59c69a865644fc918ab0ff27e344a319318b45c27ed4aee61d7b0918ff4e42cd2f3ac18a68a1ea5848c75a9661c38c5ba7e14316e9fb62c885f887ab248caf88b92f17746d4b15f4c5693940e11925dc2eb32a59590c950c1e632470a96c595f06896256cafa7214b2fef096936a4d45a59531525)
)
)
)
)
)
)
)
(br 185
(br 119
(k 8 17 0x2be4e4a583fd4b0c916e21dad3d26a42c4d15141d67da6a06d8fb60d1b17717765d4b1c25ac324b48c18c952ca9a4a4e4ba83cd4b2164e4764799929aaba1924bc5158321635ad28352d6a8a4e5355b41775e53f08788738e6a4db2eea594315f2d66982d24b9422c45a4b72a6142a199242c3326942ba5b8b12eece96d32434c858bd992a1a7a668694858a250c0ff52c9c93505b98a33469a86ce91a1f4a0870d4b2a62eaa0979272ae88b90b19a34c67a7a7282c54b182384af8a5943394a093504d99234446ca19ca6553d059192284ad9432824f4cd28a528588d30b584516e5f8d33cc284284c5366114db0e217e3ac12f2deb48a5b0ac58798ab1b64d8bf9d64b83ccd31d6bb84d87d3161ee57ca993d3acb7324fd)
(br 123
(br 110
(br 177
(k 7 17 0xd68fb21a30ed7801ade354378a294b43c16d2dcd1182264368ab12a28a56469c9f8d6afe29d4305d1822acac94b4343f41fd436bcdb06db5e1b475cacb16708a194527a1fa409853252f0709312da4e45b4bdb169798933c1a76bc869fa2fe9c9430598ab176648e14bc28a9c99ebb84bcbf8d51826d93116e5649c86d8d350d171a505757f3f4b68b6a72a098b262565230db1062dcc5989020cc596e294608b52cc538304b314e6d8a350cff)
(k 9 20 0x384ab2462dc678a19fe1fe7584fca1a1a1fe384a90ca9aa4a90608b97e6a85492f21a204cf2642d46084bcb71a64fc26c8993933c4c4bf20c2dc5d85149cace4c4a597e06d1529c9612965eccf62c19e5189722e22c1aa5b92322e39b6e2ee2ac208d507348c2fc5ba2e33c7f86a8c119e34c1aa9792322e34c28cb792f296678ff17c28a2b96f2965f85149c9432dd9762c48c7f8561c228426c518c11a62ec5f9a243454906d2828c5f0e613f28cb795d1592a64fd0f2dc609b638845c9f939694182514ab1521c41d64b9766d8bf1fe02adc53661c45a90654d2f33c451171fe2ac146689aa16e2acc10a333c5b4a19fd08a10d2da1d445304d28519aa6d89c85d8ab354978ae1d636c668cf1b409b33cb71aa0ca354c1264870c3a1e1fcae80972ed2f16e508d10d316e548751821a64c8408bb1fa1026690d156529b63162de5ecc58eb2ba514b715636c5f8a305bb6e62c6d9827f89f82d56f0b7514a5a5e08a1b4b695d156334c28d11522953933cb303fcb316e1d65d87eb2618225e7eade5ed4321e5640ab5b436895665450a90d293262cb70d2a7e5182646d9593661465ed8b6746c4d6a6216e2ada91a516e2a53d4bc1ad25e9fb4a52d611ad0732ee4fc759414f4668398eb16e599fa3165f90227e504a587554b27e97b0a34a0bbb4ad88fd50c11a62d991a2182c38fd27a5b54513d21e56460abab589f835ed28cea965bcb0b16296bb8598bb21d2f33cc9)
)
(k 9 16 0xcf1432ea648bf4f4b52ba16e6690d08794b434688918b6a1e668a319251425c694a513f14e25ca10c282734e598598a528c43c979b325c1b44b8de649fa6d8668a921a26c296bb97e61c21a609850fd3256f0cf19a43ca282cd6730e929851fa6d9a635a21e294368c93443ec32531046a7e68ada1743e8648c136c4a8a5836cb917e52cd314b286504b19a55ec3ec9f8b72ea34ca314b43d0d036d7f27226233cd3514192d28d343c564a58c95ed5d0164a50da1bc878bf10f48c9f9160bf27e3cca516e8689f82f94a6143349b1926d9fa6a82b2469433442c2678ff0879426d87995319e36cd14346486886484d9e61926989299e2dc33cc14f4b5028d8303f8bf2cc459e654c5bc33a1f45096e9f9532869184fc2b8fe1bcdb324fd3ac57443ccd1fa1e63687e89b1a25144a9b6022ca117e66a4a06f234aea8a67816e29c4dade4fc5f9fa254eb0644a1a4a504648b166414e6a8c90f322e614bf3f43f4cd294e1)
)
(br 139
(k 8 18 0x4f4a084b2c65b82f6988a1ac625cb70ac88593134ac59632dc9aade2a68781accdb7e29cbf394654b18b793d296282698bf5a458c34d432724f5b10a71a65184d858d5b52c9aa1e21e0bf21eae88d90b2be4bd4128619a34c628bf52d8b10f0b4aba8d84d4bf21ea5b8e2be56ca1ada25e5a45b4a317e34c14634c5f94ea593926a2bea195b58cfd36c2dc6541fce52fc538a316326a50c8582dd412b252ca19ba699c216e28256ca98aca966e869a1a2969a8bd8a5b3a4bcbb93515b2d65642fcd3097b1644cbba963549a8ac95d4e5a518b2724349a93158c2ba9caf227a4bcb19391aa859ca678c105985f98952c9883125f9ba36c6696d4f51b286286609fe036c6892e35e5a4bf116c58ac9fe44c5657752c1365dcfd2b254c9c93d46c296df8ca96d15914b6945650b62c2b2b498526d6f34cf3)
(br 135
(br 117
(k 7 14 0x17b30e6453f2ea27ead9592a652c35a0c92d2628e15753f2b65643249a8a918218b2ea6496a9e86d8a72a6a5a4a0b732e6d83ecb49bac882dcc91ca2c4608d30e533c2bac38b732e6da7a2b657d3102dcff1c260c898db37444ccd86db065d4bb98aa283253d2f2a9a36060a7a4d4ce8c52ba67814644cac9c24f4872dc71cd2a4606296e439b62cc52c5b8a134a48c6d8b55e539)
(k 9 22 0xd52dc34e6dd8b05717e294e39360ae96954c9f8e613d1cd0b0a15e412f5a4c993f65c3597f12c28a6e8b119a31457d3f26ab186289c93d1126696312228c9b2dc2ba57c979b325d6736c314af8598bb1361672ec4b8b52942d5592d667846ccf34c2cc698979531452b257c87354b189b2dc0b74bcb385bad6a295f13d564a9a160979532ec5190e1762cc5495302f32e5196e6482b8629251aa4386a87d14a26cb703e96e26cc10d38b352c3059310e216b192e32e59cc19466d9f612e21a6086d8548b75749e89fac25acad8ad8bf4bc4bd590bf18a36c36ccf0c52fe5b4971c5362294b55140ba306cea8a564c10cf12f2cec497b52cdd3fc4bc6285195f1423147d83d8af90e0dd5149f94b09caf26a55d28c434831f610e62c8b59ccf0ce26c204438a32a616d2d4668a926a6794e043ab225ed29794e42ba12f674c8c1a5b4dd5149f96e16921ac593927e31421c418a31b718a20cc58675dc20c8993529ccf14527e5b97e0dd2da978fd0cf2ba3f4669834e44e4c3aa68582ba7f52525e5d8b399e0c516a6e8cf176a295b2b211b374868cf52c9a9fe24a584ad95326a4e41ba3f5390fd51426d3f17928a5f96e27e5649ab2e09a9464386690d1ba1469799e19c27eca88312f33cbf59cdb0644dd46c6d85b8a73f42ee56d590acb3ab38fd4e49a9a6708a59350b32b254c62c439630b72b254ca59669785b8a32d652c459352a66a9231770a52cc56caea7a56438462a9654d1b13d26a89829ca98b746c9b33c8582eea5a5e5747e93527a0bf4f4b73ec61c4fd5f2d21670c397eb49794fc6aaba56c236584b7564335530d54d433cc195b52cdb06d9532ce2dcbb9612163f53d34ce5)
)
(br 151
(k 9 19 0x2be5f82596e21c3946284fcb7ace29cb485daee28cbf16d1792a67e96e70802f69416a389aa1fc4b8c61aa518a291b21c5996e6e817634a5ecc39466e96e64871c1c5970519853eeb194e6e820ca70e665cab18b59c282c596325c6487e9692fc2c64fcbc96e7082f89b1722965f87316e7d9b60ab17e25ce516702cc8108714e549ba8d88d9161baa5859cba8c614cd39771665d86e90d3542ec971b6304fb33c08752c5b94114b10e5fa1a5142961c2a093d1a25d858d0d17752c9e97e728b784c4c294b2b68d8a596314e5197e6e83f95b17628a28c5d93f30a5a4a70694548cd2823247f32628a518734fc8db2e19a64c5d8c959cdb3fc36c9e8e50b78bd89730e2dcdd3ec33c539ca0a2b0e5a58b0c394119233c5f9a712e4186358c58c728e66d858d3d28a7f97617645a160b49b6a090d2b654c5642c6afa7a54c859ca89852d7723628c52c6a8ac91b5dc514ce93d324cf11b59c1329f91b296216324cf15630e52cb325c13633c518cd2264b9b61f63145f8e11460b699a4b9b67f83ecac95327a8d82d2c59773f54b29cf3)
(k 9 20 0x1ca438fd12e20d1b36c9184f4af92305a94546c92aee2d63856712e30459cdb3eccf0c197721c36c4d96d14671c28c8daee6786ccbb99eb383f57724636c5dc4d99e4b9e60573cc52c7d88daee48ccf1b617f21d873ac0a346ccf24624607b5bce191b33ceb29c3542cdb3021cbf1cc5dc14226c5aabe264628e6648cf17936cb18c183066e8922c422cc5324678db28c33a494a1b062fe58492b2219158cc397936c584ae96332e67a460c560c3f8a09b6599d635a0b360c668bc9b67e8759774345dd670c94f42ba5b4c51c229409b18a649d6384fd5143ac27a17c3f96a334c950cf32dc27a33db718a334c19672962fc0912d2ae89716728cc514b14659d0d1760fe28cb699a6d82a4a588d314d28a516a2042460be5f8a73cc6c5430c12ccb192534452caf886a82494db08d17633c254b70d10f3574b68b695d494c504b95f4f4a5324eb1432be1926699d0bb4344355d2b65645f8a1a9634a5753528214659ca188d1762d5453841d69f8b48678eb1b62e26646a4eb19d5a55d3266245ecb3ac29f874d3d56c1925f89f97f28c5a89f9633345b53d1632dec8a8233a0b7324629b760c29c5b96d4f42fd6751433459cbf19ea5a360eb17e36ca5a365fcc1017c3e8b7b1626ceb0eb57c59cac98220c59cc198a344b715f2ac60c5296633425c668b49451d6608a30ae19c19a8d94e14630433ace6da861a557416eb38b527aa28ae8b55a4b09431672b260ad66e829c75a7e564a090b0fb04a8a519a6ea7e5640a33347095f6b4c88dd0b319a36d3d5042ee5196952d1b0b19d62cc688cd0dd19a19d29ca336d43394ff)
)
)
)
)
)
(br 227
(br 102
(br 90
(k 7 15 0x6493f19e2947e9c6117164d51ba598059494c9162718dd27c16e7990f0e11e6294f71c614b3cc38cb31ba58c973442863cc358f738c34c798e33849504b89f94b2cca18f74944bc5b9ba1727e8c58a116e50c6a4cca4a3f4e1204254166678953749e85acdd34c7e8d50d519216656ccf38c1fea59e68d845c7190b37531)
(br 126
(k 9 19 0x2ec598972246288789f12e588599926d836ca738429c4bc9e96e294649be21a16e324b318a79815686a1e7182dd411a66945285d9927789185b8bf1924f88b92325e42c7985b9eec58c58b894a4fcef0ef1661e6375231b435424643cb7224538e115615d22e558ef12e5081712bac390e8792f1de649b61e614229c9791736c4e4a796e2e4c526c42c7985d8b11a63dc3dca79e6918bf92f27a27c504b32dc2ac3a83c94a25e21e4bcb7176448434628735043c8452c4db0a13bc670dd0e11622d23743bcbf166648698f31be3bc384a08c91ba21cdb6b44945b5391692725059d0f32a63dd9948c4f442c6fb3a528da162f4861cb4a965fc5a4a5a9e2e43dd5314b142978529774f41e643cbf16637c7ba7e86b720fe22e21cdf1a628c5d85d8df17c2821142842c93e15352da736c16d5fcc39b65dd3f0309531a9324f710e97816d43d4128652c979b68b8b70ae95343c978b742c1535bcdb22e1ba879a6052a1a5b46ea824fca59be5985584346a4a143cb3162166858df38c36c5d91714a7782ac21c0b2598fe509b638421cc91760a78b26d8df2dc2085b8d315c7786cc8b89736c708a51b49b0c924642c719724081a64f51717eb485f8f75049186953d27e6541be27a7b8dd50477b521925a5815756b)
(br 135
(k 9 23 0x728ef504ac95329e3846e8c19a72165c41b93526c593504b4ac6374b3819d4f4895a55f10d0a51922c45fa7aad860cd390b5bcaf95b5842feb795b2c6ac8858af90b2dc408c94c42d256d0d2625746e96153c3fcaf9a70e30db0ca3fcd15d436caf8ab20d4b37c4f452c4b95327a43477ac25d4c113f0e152c2166f8434729be1b4af8529c23dc6d96d504ac8c396d1b69f9535fc1caa094b5d4d504388117e9f80da96294ad9530ce8c510e2cd3f02acdf17e418e31dea58598989613ba6287d37aa09533941c6ea86d8c59311625b89b1de59ce54f45d45d425cb38ff0ab36c4f10629e5b9536a41c26e93d6055d46c13d2826f8ff1ee8682dcb31463fc6d85391a7283dd3f2a65043dd3d0bf394810cf1b61ca5846da9654ca093d46c1665b8d519242c6e93f1ee98a5e10b316af95b1a906b344df1ee2be7785ecaf9c619158c64967384628ef4fc2ce574df1c662d590f727a37d2f0bab163bd53163246a78468a3062ac62d2689b648c599530df1de64a9692834c508db18a708f71de07f99e2dc3a8a5374374e31aa598315250d6a4a3043295d38c7794142d39)
(br 180
(k 8 17 0x18a3853f25e5f8df0d3156494b708725c4fc5086d8204ab1666f92f3742dc599922be61c50cad96f64c50c79a7e4b897850c972d69f8ae93d27ec397b28c5f8708e52ec1e62fc518bb5dc648871bea59fe2be314728799251ca5bcaf99e2dc0c904a71a7e2ec518e53fd230bf94b1412960972ba9e93129ebf99d57cdf05b88137c2a96f0a72ed2f44c6bc67897825cf31464bcd12a6a581fcd317656451af661c21a2fd5d1590bf38498ab615b2f638d7f25eaf8558dd13134c4b92f2bea18c0868b2e28cac92f52cdf0204df50ca596619150cec9310df14a48c25e53825d4b2826f9b61be5eccf1c625e70a1a0b714a384892b26eac68b85b83153f2fc6986d8c952c102698bf0c3b5e4c4a18b72f664a7a0b72fc33cd3394ef)
(k 9 22 0x4f50b09e92558d5f2861e63bc6f821a6fafe5ac97ac6a083329ea82325750dd4e413d6958713d11a3255b1ba0c949486aeea58ad95d16b1630da8b96f16f2ee77837cb31e67f850d312ba1a61e6418aeaead38598aa7b858c628da3cd3f5045fcb08b093146c37c5d9174f4ad8b1a7214e3246f9634fd5f1631fe1aa50c929593dc1acaf8814fd230f30921e62ac27cff22e6f9a50df1e6598798ff1de37cc952c0c937c5da7a2c69f80b744d7f1675bc8b97537c6a8f32721af2b66fac613d19d2b66f8430ce5bda71128d8858ef1fe3cd3f5040ab37cff1e617e15d1752c1c63cc67a7e34d2304c3fc4a8b113d29637c558b11768b87085589f16650c989be21a7f8af9de5b8ae94334e494ac93f2967b82beb3a3634c3fcdf1de13f1e6a08928f352c37cae9632624f5873dc1ec558b58ff156564df14358c5050b45c6d0943dc1566f96f19e3bc1b4ba9ee4fd410df0ad936898bb1c64e429d3f57c27e494f72be45c5da460d53dc6f86aa2e3bc79a961b89f82ce5bcb8aba5d4b195b37cb09391e64fd4106495b37c7f93f57c45c7f8f352c7f5ec4bc8989f9fe1d518a9f9be17b59ccc97117722e4bcad94f46c2ce3fc97b265ec8d9a31de3cd3f36210d1666f8e51b646cbb8528e12da8b93f58d4108b9771de53d4134c4fc22e5dd6327ea0b22068a2e53cdf17e5dc6e88da7e1e650d2f1872f650c9c9fe1932f69f9773bd4b0cf2861767f8679b62723fcf348ca3)
)
)
)
)
(br 110
(br 152
(k 8 17 0x22e3fc5b4628b189f2268585056321656c9ea2e29e4f4ff13d22653d5f0728a92825b53d16d59cc8ad629e2be3953d624df08796f1525b8878249db14615cb73ac2a41424089f2dcdf2ce0812dcb69ee16327a3950f27e3dc54cfb33c13d1bc176379ee33cb734e8b86a54529e35a16329e5bae26fa160f716e15c5bc7597e36e608c5514ad9fe9785989f1560eb4bcb38f73045285a4b18573ac38c3acb73fc16b2a4b712e204df0e359c1416c4a29027b9921929183fd691ad58cd3a2e0649be59d3f0ff1beb78d8a8a85a861d60b32dcbf0b712a608a504bca99660ae6e4694ce88d204b73ac08728c6096e7d8bb1c61db2d24fca1b5a6f8644b5b8a3aaec99d1025499216e16921cc48412046449f8a32a45ac408c53947f87a4a92ba152728fa27a5299e1fe1a629471b4e8ba362860c5264ae8955ac4bc174f710e4341c96e2941ad4bc4396e21e718b895d37c254f7324d5)
(br 141
(k 9 20 0xe31d62fc558df21c4b843c978b237261c38cb51fa3ac8795225e5a47e8eb394b719d1561856a437cd4a8234ab09922ce8b9022d22fea2830e57d6f1761fa7190e8787299e14e9785b9d616e2fc418ab18a709b614536e8b8384db4bc514df5ac2dc598e12be1775145a8c1166a19fe1a62a653caf96e29e4f46a9be28a28ac88c5a7a6785f82cca53ae678d506790e2fcc94bc37c6994b1c68b82be2f8830e626cb714e2cc2cc5397e33cff14134a6456b0b316e574d299125e2baa294f2be50c21e7287f0d99fa9e84b92f54ca2a966db4e1894bc16e54c558b325e648d50e345c25c5bc718b343c679b625e59d6b21c33cb59175dc16e25e678bf2a42fcdb384282599a32867f88b8ff08714e6087525e2c66785716756c5dc57ca194f6046f854d0f29e57ca0aba386a28a090f1d656cbbac61c23fd4b0ff17ebd8fe19e22625443cdb2dc2a63f95b28652cb318b2fc250d314a28a6783acb33243fc5b8db30462cbf1842be6086d8ff17e97aded3c1e18533a3b6d48ea9a95845b5811e4615069f11811e5e50d386d85717eb68a5bbaea83255325e505850598cf2647f9cac8850caf9fe19152ca7a1e2a68999516a4abea06d90e33cbb8bb94f2725b8a743c07f306439b6b388794f2960a99632dcc93ac11c599b61b6538a797e10f2dc5399e9781f6c58831673066296e29c2cc539b6145296c18a72fc5accf3fca31430e21140e306815615cb71fe6f8ba1140fd8356308a709521b62acb58dd8db45c2a47d8eb1a62ace11fe4a82945597e34c62ccf132728228c11630b719e26c558ba54ada0db1565f8b51fe369121be08725e29cdb17714e758df0539b637c4b9fe0fb4bc4d8bf33cb33461b64bc538d517e33c33c758bf14ed19460db14e26c518eb09714e608b51667f8bb50c29c36ccf38d3f)
(br 174
(k 9 18 0x1672dd3d29e1465c4b48f706db52565450b88973dd4107fb52794b8842c58d5f1ee3fda92d2a08ceab22be624c59d92ce9e94f27e6f83fc6a4d52b2a28eb10b4f4c15fc2dc34c4f8b71be628a90df3240eb1465f8df1a64c8a108791736c36c8b9aa628bb14529e5b8878eb1be2dcc926c514858d510b059da72fe598a927a878b71ee6d834c549b62dc6aa46338b889b1664344f4a10ce8918a316e5ecbbb525c4f71a91a95c50f13f13652c3c9be6483585913d28452cb31766990214b3022087902fe11324408d34f5853f461cb486d9fa06a7b87e9c31f10da1fe36d89182c3819e50a2e3247fad29e9530c593f6944f4608608d50a11aa6fa2e27a9fad227e64c5fda56a5450264648c537c27ef89fad4a82b58b79231632ee33d3f12345c28cff0fd57c66c918614bd9772cc439a543caf82643a9b614667a7e17b2be609fed4833c6a8bf1527b95f16345c7fa820ff2543fc9fb3a7c4f28ea9e56149e8304d2b527d4ea9f13cb00b1233a21e4fda556539)
(br 196
(k 8 18 0x146c99b30df2d2226c38eb1ee645630cf1fe14f38c51864cc09b6878fb19e3fc6f95f59c21e48cd51fe36c2ce5f8b33f5910b316756caf9634bc3f43fc6a8fd1c2b092f1be58cf74fc16aea870d2366464451b4a6c4758b88695233acd8ade34a4fcd8abe0708ff3dd3f60448c9f917306bd8362c89d957d6302b8293ac9f8304db12e2dc519fe0b71467f9be25e60d175a54306dac63ac7b83dc85ade45d4321ea98879a51532c2678df1fe14336c36cc116a2fc678ff4fc6bc45cb793f1fea1837c978deafad29e8294fe85fcf72dedd96334665c58d8b30a30a2bedda7aa98ff16727a4bd3f03fa6d8cf2ccd2a1e10f59d2f06d9822fc758973fd5b0b78e11aa7b8ff0f745c4fd5f50d39)
(br 64
(k 9 20 0xb48b888b8ff104aca8a36e9f8b19451c22da3ac2b9fe2c628262c919ee57c62caf8d13fcb7017c4d9922ccff0b496e8b8a0a1657cdf02cc549ee15f2dc549be648b5265430bd9633dc1feb79632dc3248b93230656410e17cc92b236821c4d952208695b12b25149907fad22cea0b166fad63621ad6a4db1b13522a4a18da362f29fd31657c16659db1197216deb0a27e43cb4850d993e26a4f0b4a28254833cfb0b3976a1b629e83ee548db12ad8a1a34a61c50d710d2ae26e5453c2b687596f1522d261cbb19e21a5f9068cc9b16b4868518eb5b4db0a794527ac39691b45a4d290f27e27ad8abf0a811357d6927e58d3d21a306514d8b522be43d6d8041451f6d295f33c3acc92645a4664193306b3b32c38b797f5a5452b60a50b72ee64ad2a195f09f9972daa28a193f5a5410758539b637cbb02a5431667b9922fd4b6752f08595f34a0cf2dd230d2a5e87ade14116a5b9a51be43c9fb2628253c16697a7ec3850cf71be43caf95927a1ee50cf1a7ebd8316a1a5e087324df52d610df09b1427084bc2f94e0a59ee25c878be13e399426d8cc99511a5281be27c6b45f3dcbb0398873dcab12e0504eb1464fdad3dc03c9464394336cbb8eb2160dc972cc1ad61c871be62c2b9366487192313d0c38fb665452842949b0f721643c5a42f9be48c518fb0758fb4bca7936648b32dc4bca593d22e5a8b790f1452a653c9e8a295f29e504a12dc2ccab10f26c7085150b1c226cbb1171c252cb534cfd)
(br 218
(k 9 20 0x61d6d2fe5dc3625ecac9a9344b68d8952b58d8b22a283f4ac9391f6b18b5aee9e9610d31be5a41132162546d96e29c6bc869ee9784bcd99b7645770df45d6350428a45c6a9612728784e50f0de7b89e94533c0eb1f65b9171ee7e8c9b665b52f54c1b60db3ec919eebf86dceb1ee4e48b9fe0f196e758bf9ee1d63dd634bd430dc85d8649be9797f1b15ad8710f16e33c16e649bec987f8cf30ebd8678ff0e30e63fcb309914a2284bc7fb0e43c874e5670438c94bc4bcab0f748c8b8628548a3324529fea58978c50608bb3dc878b38e32fcdb0728c136c71a1637c1c61d46d9822a4688e114a7f85fcb18e13dcbd87092f59c42d7733d3f0b1a8a4f4b393f16306d98a26d3f2a66a81b67b8df0c91827fa960c12967f86fa2eb48132354db14a565172165dd630609fe9fa8621e043cb317e4c8a536c2fc759922ac6fa96042c6726474cc95c4468648daa282fe878f714a6da7e7e82166d8a51fe37c7eb2630ed994304f56730661c519b654c53cc39fea5ac21871593dd7f0a5a2e5f88b99e0fd64cac8b72da14aa599734a87866cdb30e58d3f14b3fd3925c25c6647f92333cb589c94b28ac584b8ff1b41c642c6a95629c5b8434b725cc10439aa2dc6781b41c9aa4b96a0d125c4d9b616b1fe2dc6d8d60490e6468d51e42898a1fa50c398b718a21c558db07b8df52cb192e6483ac4b93d344b88791ca2e24bc5ad43282868345a9332306b8985097434db29429)
(br 229
(k 9 16 0x858eb05d8a34bccf08597e26cc3a1e37c3f45156b0649be3ac59a5e0ab1bc699431c2a986aa4636c6ccb68d333cf701fa97977246384a19ee43d6319e1b634d0b16937ca709c8d358c34d870b19a5286379593dc57c8596343c5654b15937d17024a1e54c62d5f15f2a63acfb2ce2d65fcb384f4b69674bcce8b89915fcb5b0e5a41cc24a1ea2864c6f9d659cc08d312f45c7b83ec6f9d634c7b90b5bc57c7bac6a1857c7b90f326584ac943694b789e95928657d634e4b716d2be50c9c8678679b6095514b70cf21e74cc953c18a3045f9b61825586d99e0f721e3186706316628c4f0f715cb710f1be649362c65849ca2616e6e4678a19392b2b19130234b71b66888910f3049b1041392c67b8c389b45c8595f2dc17e4c89f16e22e5144c90f564282b788ba864fd9536c1468786d9ee50c5b8df3245f15f117192a18688d2c1a9c9610bb2e2324fd0e51920cf0c25b8c93448d1563542dd0d2941666d8b72c64e4878df3ac97)
(br 251
(k 9 17 0xbf9bd13f0d114aa294b674a1836c733529e8b39a914b0391fb089b10bf1429e8a5b3a5481e4209b10c26a5bd3ba2b6ce9ca0e11d60ca5189b14a308a904d8a51842914b18b4f4593448d059ddd664e29bd3625843f43dc67af6385a90bd98b344a28bd8ad9facc89f94b3959d1b4674ca8b1baa14348c978ad8b7326c3b32272246ad8bf21e25eb089f9536a4d15b458c5bcb4a864bcad9592a61465654b0ff4fd0d0688952a643cbb95f15f21e2ec71a2e5b8b79872c64fd0b16d2161ca059234d12dccf11727e43c3147b858cf75b4afa721823144d88796e35436885946b0864cf72c66bcb795f27ea18164b316e09b2168793f314388891427e9b61be1662fc6f9fa50c37c898cf26cc902d53d1825b5430df1431bec98a30649be3054b5843042e86891a9c85b85b8df314448950d121a27c1fc7530427c448ba209fe0c50c21ecc11121a2108508c112a2dab18df17413e4a8890e4228858c506728a608cf2645fca996919e648fa0fd2866494f0d68654e50f1be0c91a2a185b9be4e4ff3ac36c6a8cf1562d4728a2845cfd1be42cbf1aa16e42c6a9763c83f4bb2840fd1660d11a6484685b90d564d129497)
(k 9 18 0x6d92f0ff25e609431fa37c64478cdb91a5b421c9f91756cb185bc85a7aa98cd87f8558ae9196350c16ece99505dca1b3a58db16654109b1c228c44a965481874fca194b675b132208990b1f6979171393fdd3042cb72465496a25e6c4ce9691aa67b321437744e4a29435b49e833ca321654baa2c837c2d24fca5b9e97829a72166a1830433cb48a36c45d17b8046cd916746442fca0b3a56dc566418727ef8897943272b6b32764de9610c16c42c25fb226a5d51b40e6ad85719227e1045b91a2242dcc390b1ee4fc9b0d50b73843acdb29c1c233c919ee29c1e332461cb48cf13646a8a50cb728c19e2d46a83552f2d6c89691643e8450d5184a53443547f9c51170ba11470b3a2fe644e2897ac216f2962f6b4bd23065bcbbb32cec1a1b61aa598a3156156354a71b42dc558ff09b0da649a508a9e92a27233c2dc4390b1172162824fc3c99e469522164a8611121432dcd10878db1563f4a911416ebd8fd216528628df16f2dc67932728a192f1461b72dea1ad256cac8b7aa61465654b0c514a10e3229799e1fa70a7e8686786d94330418a156648b350c6d09f1666f83246d3f4264468a50b73243dc5a9fa2c813638c2b8350b23fc8d2dc6d85b8d5286164c914a6885b8a51fa15634c679321b42862946791a688893943249c8c89aa0c93546d2545a445d6308791736ca98629fea5845c6796f265410628cf14a7fa7e8686f8d798a27ed296d16321e6946aabe30665cb395f2ee5bc42d3f0c91822dcff0ff3ac60c3dd930df22e3dc7595f2dc509360c51827f90b19c45c4c8ff0ff4f464d6d2d5430b702cc671464394f1d63a65b9322842fc5d94a1be648434a111a294558d51123249b16a7e842cd8842db15bd412be08595b34687a7ed28c88afb060db69cafade6154b58429657cff1aa08b9aa504db16e3fcb319730afe84f5b1282b18cc96d6953983497)
)
)
)
)
)
)
)
)
(br 134
(br 112
(k 8 18 0x1f63ac87854c978db43c678339f634cbb1350df50cb716f2d23229f83fc234df3ac13c4aad22de5fccf27e538878d317e3226756945c37c21c28cdf4fcadace1e617e36d2f12f1b68783ac5386f26abb99e37c1e69f90f29615d67097ac66946f8a714133c28252cbf286b4a2ee58694c99d629eb48a193521e54dcb2dc6b0d9b0e58c3149786997e0df36cd99771775ac2aac6a09592a64d41f6b18eb1a6a18b1af615931446850cfb2b25043150f1ad3f6d43626156905396743c294fb16357c3ed6b4fca983144a8db146b497b1d658c69a86c48244d11a60d321e508d136c2d22c6a590f2b29793527e2964fca310f1f69297e2b250cbd96e408718cc9c5564af86a4db2b23fc6aa9654c6ec38a354df1fad49995055d)
(br 106
(k 9 18 0x2be43c91a7e4c42fe625634d461caeaa633648d430918bd92350c97b3258448da952cac812358d7f0f74c50f0db17e5bcfd1464bcae8ad9770c51823ecdb2462954b14f1ee4bcbb8bd9f657c91a8624662452a7ed284fcbf97b2de14648da90af9fa28d710b76c5a51e427e3f5a513f2a6245b10919f6564a309fa9e56cac95343cbd80a2da9cb12ecc86752306536c97b62a582b2ad9773166d54b31250d756e421e4bc5845293536ac28d98f325ebb88796348d4b2623aaac858cfb1a65dc9895f246a18ac8aca9619e9184ca1e21eafa7ec883665db0e58c1e634d4f4c4ac85ed17038d0f1be528b93f457cacaea0d63cc6fa5ea585b95f0a50c59b65acd314b2f62cd2345c16f37ca58873ec8ba5ea187d9592d617e918bf92f2b287a7eb485b8d322e2be34ccf0bd9721c42be50d2f3061faae89f16625e3ed6f2dc5bc9f9872ceb59be17e0b71663ec5c8a52245bcb188776c2dc628b91222a9be1fa2b62ccdf21e698574b1a2e1ca58d0f1f6326b492e11725ea590f2c62dc22ea596325c56cb396b574a336c37c6986b12e16625d6f0698a345c9fa4627e59d6b3cc294294bf1e62c4678d31b72dc2e4db3dd41)
(br 114
(k 7 18 0x9896e584d325e2d22d2a090f37c2965f89b14131429491a862dc052a2e5bca7ad25c8911322cc25c5998a56c2951337c30a265411632c4504a543c2ce7d8b721e2ec504a58b32fd2f36c1431667d96e48c1672baa096e2c4c5028252d692b65c9be2cc58850ca74bc5d9b614f4bca597e7f8b7834d3d0b718aa093f37c16e54d0f18a18aa095f4bccf)
(br 126
(k 6 16 0x15f14b0558b737c7b9a62ccf300b321c4d94619c5b92f43c798b18b115b0fea792f2fe8b9b603a8f20ea5fd5b30a0e61c56936c504b737c9f89f9d6628e3)
(br 98
(k 8 15 0x16910f2c651825c608b321e21e59d4114321e60c5d87d96628c9f3fc2dc1671eca156c27c9716930416f12ea09663049914b0fb25cad8b321e3a9b626a2cc36c7fa8216e3fd0f33cdf03048714b2d250c5a4b31d4679be698ba85c87513543c43d4f0a31721d4ff36c9f88d0a09b644cba99e2c4eb02fc919fe33cbf9d660451843a7e16f2dcc3ad205b96937d4f15914b28d2f14f45c1c46fa7ee586d8cf0b327e7d9691a61a237c3acc18a30ff2823fa965d464c3a9a55a46b6d41693ec91a864d49fb1217e2ac918d34c4f3)
(k 9 18 0x1a60aa5b85d5b13c24081591c42e9be5b85b8eb2fca509f2862fc4bc6f99e0df17e48ccf2ec07fad221e67a7a4d4a19be5b85a49f94b12e5f850d691f65b9e64684f94317e246296564bf3cc09b4fc9e97e4bc6f99e08795f4f49a94337c7b8d32dc4bca18b72ec2dc8914437c978a31e619e14627c4b9e646852cf32a4650df1ee0559f6a18b30494bf234e30e32865b8398a58468ba7194a1c67b9fe0c993f2f66f9f63dc3fc4b8488e34d45497b52c4fd233cc2ec538b716637c52cf33ac50cba812e5f8e31f6469e61232867582fc8d1935a4f31c6528af8e31ee48c8796e6889f83ecb593537d6305acfb21e5a53d29e7189e92f1eea98f30b58f32fd2333c0bb1c69e95329eb490f1ee2ce52cba93d07f14e8b8468a13dcf30f71690afa6a2dc378712353d1671eea799e69810e2a887ad29e925052c871ee14b37d0f122508c485537614243c870a195d29e0e4df2dd691741368794312221e509326d9820e321c0438da43ce31d65f8710a590f38cb32346d8664d890e14b1465ec919e61e67595d234296518db1c614b3cceb644d1142504b115d0a18ff37cfb2be0eb3cd4b24619e114254369e61ee759a606242ab626b5691743dc9936c2dc28c4d9f61f64b8a797e04096f29e52cdb1e66f9a617e34c25ed49910d35a4304adaf6798928df0df14e2ccf30fb1be678b13ac8d344b9)
)
)
)
)
)
(br 158
(k 9 21 0x12eb48bf031956204538e309a941156538ef2c43062dc51bce0db46c978a369415f4bd8b1f6b181c4b11121750d6b18832266d9be5f8294b397e3ecbb053a2e146778df15927237cbf0df2d64d48916721e6d9a610f33c19e45c5b94e38cb12641f65f85f8b743c2ec698cf3ac1a68790b1fe0e31362fd0f33c790eb19e1a636cb38df0ba5f87d136a09521315a4a094b0a527e62c448bf2ce6d84d417c1e96e36d172163bcd32e45a414e25cb117e7f88785d90f3fc698972dc8580d65fa5e1443e96733cd13940db1c468ad22a4c10a5b7a2a4b09691a259c1de4d8b914259c1be3bc54b323ebda648548b499929668825cc5ad257cc92340b72fc85899156262afa2e3bc4bc9f88713217e2e443ad217ea09b61fe12e5b90b344950b494b14a6f8f716b1de798eb1c642c17e4382fcdb25c5b8664a913e2944b8bf3dc1a72fc971464bc7b9e617e1f42fcf70f725c17e5487d2dceb07b8972d26d87b96e4084b8eb21e698798833bc27ec39a70db10262c970971d65b9361ee28634cef2e4c904d4b59a6588a914a42c034cdf0fb58d692c4d29411225f88b92f2ec4c8224a097e549b6729fa10b45c7581fe318a32dc0c12361b47d10220c971ee28a3dcb738c10e1fe57cb7254549360971ee7192f2e42ce2dce333cc906cc3598743d251f659ca19170a72166087f96e1f621c549351fe286649d60a51fe979252963045b9ee688fd068a2e33c648f705c89b16e57cc93acd308714312a6481a25f8c919e9f96f3ec69825cda9a234c25c7f992a59413ccb5)
(br 182
(k 9 16 0xd28b119b6b4a0b521ad34a64c6dc024e5991415c44e45a8f705d9fe34c8b8f72c69184e54524656d873222c65fc56d3957c352a295f1b92b257d3943d350b52720913dcafade2a658c9ca1e21ebd9911911b6143644879394d419343cc8a6ad486db32262236878b23c2664288b51921b46950f0c961c43d913444c5710db1673dd41514d504fcb787db32332c087959c9795978448c879bd10f4e5b90c38c3a7e5edbd3ea234c91432a64fc2a6c584bcc516662ceb1f63dc62c649c687854c9c91b43cd31992de34c4fce31d63dd230a999e34c6055b19117e71abe5aa4a058ca995f2dc48ca09ee17e9f9927582a657ceb21e6149f99245cef1452864fc50ca795f1872ce2d67b8972be9f985195172ad99209f12e648b7314df0dc8b128226421c5d2a4d69710a7b721658505894221c328da08136a43c2acef21c1762cc8119718a2ccab25c12e21db930a7b8c28c3b4a5bcccb2a649b638c30a1c658c2bece98b3ac1855b36cbf0eb34c5a81452825489f2fc699d65b88104fca930ac89ad1361996b4b0902649c20c8992368598db1921b93246d6641929f953272c28a2864c9f96372cdaa8257d71354fd)
(br 174
(k 9 21 0x2fed489f88b8b4ab64fcb3a360b3226bfb525659d08db3a5b8505d92364c81febfb3a60cb8bda05f8b737cfb1a61fea59821de3fc675590bdace4fc77b523856b0ef3525653908598916e34cb4a1e23608d52ca297f272878b715f21e48c9ca2e2be9f9c608929e4fd6908943c4887d05d8c516eb4862a820fa26cc927c468b59832be0873145c89fad21a659c4d8b493f57d4136c6d05a4ada82514db2d68b86145a4c53126d95916b2345a47d16e5986a46a56b2d2a2864a96689be18728227269a8a34a34d0f3120bf8df6a541312564a5af67b8d486953f33a6155916e709aa0cd96b514ac95f2966f9390878a79be52c7bb52564cc87d94521e36a6748d69454c28a6fafe0da7b96b324d54d44fca799715362cbb8b38325673ec46b3a14162cda94f108afed6857cbb91762cd29ad52c5fd835a46bcc59a718335a62c9a8c5a96ceae216b32413664a96c08b49356242ce28cada824d49f83258b35ab4939312ec816236b3a1f40f7504a7a4656c0db59c3c88d43cb335403ace83e8759663bc5f8da648919d91aa5c856cbf92e48c5b8670ad8b743c859be0b589b5fc59d8936d3f0db3ac5fcef315a91691691926a4d399d52c43d53272c29fa159352296ce8fa4c42f63f5a91e40db302d6870ab29f889aa61c51fac28c59856754b5a44e475836cb90df2726285b8df355a906f8b161462ad22c659cd49312d23e8b38d6ad26a4fd5040ab6d4a0b7a5a4fa8a59397641fe62a62169564c48bb9b32b23f54b26a4e498b3a469ca1893326a43c9c213f37a53cc099936c36d4b1995643c9a931430ecca091932f636c79599784ac971324625f50d998a18131421cc952cacad23321a952c3e9921e452d6925525)
(br 62
(k 7 15 0x2460a21364c81f639541264b305921e48838c6f9710b23c8719225b82ac378da4d4b135429c43c1ca529692dcd538413e2c9352d40b49ca6b4fb37c5b9171ee5c8ef06d2d602b9de1a85d0e25486d8970832dc9b0438eb0de3591b0f71d64b8f30992dc43cd52cc2dc2dcef1aa5c99216e2d2324518713322444c8b136c164799aa2d22e4df06d8df1d658837c973246d0c49b61b46489fa36192778649d654814499394c5)
(br 126
(br 98
(k 8 17 0x2d25b93f21e48c0ab1d4a08c91e425cb11326d91705a9622649f13f0ce264ef0bf0870614792cc9186490f6b4a31412d21d459871192264971ad0ca2849136c1850ceb389198545cdb34c2cc9f8a73ac16e3386d89f324b59de2c80e6588398b12843296910e6d8b4ad605899725c5190e2e4c91b40571be194398d61412cd1b36c36cef1233ac23615c4f9b521c4d8eb1be1d677992548a08dc985087887b06d49615042c56936c29e6a44c9d90ba5848ba822d2a996e13212e264c28f2174288ab42ce5)
(br 106
(k 8 19 0x2c8b1028243ca5165911123e27a45acb15a4e50c89929a822ea1ad2b886489aad62d5bd06d26a5c42505389116e265410db694448821121721b62c9715a5ad0d696642c648b78599e15153505a5bb30ea595b26a14e26c59a8672821cdb1ca294588644e535a5c42cad22465a4b8a8216b2fc4d8f73241d043d352d2665452e2394b767419d2fc4d8b932472bfa11a6b5e509f09ab624e4790da0d626c36c590f325e2dcb31726480df53ded61c1f6c998925e6bd6302c935146a59532c625e4fdb5312d889fb32c8814e9794f0a71be3250f1c6a586f8c39c636e87a7eb4b0a24637cb585dd3507117e918c927c2de5fcc58fb2d25f8c936c65)
(k 9 25 0xeb2be5a45b9422ac5389f8229be21e5d8c295f1e650410e718652be1ccfb0cca8a56d950b714a1bc509460b25ac8d2a456cc2837c6d5a5170e313f1e656d6705194a8b8c2ad62dd1b15f0fb2d257d3f087ab69cb125f8229771d6204ad9a61b60a32467b85510e3ac6990f17627c3dc438be4080be1aca308127c559eee591b1851e61ac204df13e1be8792e0759a953ca2875a82408919525b85b8f702dd9d24a358fb11b284329d60be6f89f94109fa46b39b61b64f834e799b64b97e1431525586314b2ec798d30db1be0c63ac439a63cc970358df1ee398f32dc62c5d8db1872ee2dcf32fcef04fd853dc3bc9f9b91be4b82c96e0b254848cb75ac0db1ee2bace3bc0b22f92e2dcbf20c1a72fcdb1d643c6f81946443c9ad36c36c5761c2ac4cb2e4385a441a5e5b93606b23612440855b0e15628c9743c7592f0155af60ca986309fa5e3ac514a596f27e43828c759024f8d393f0a9902a18a325cdb3dc12e438759ee1ee559e625e4d4a996e16f07ba8256ca993543cdb34cb332427e2c84fcad939296c29250ca549351a62041a65990f324b50b70da514a584fcfb31652cef09a9e66995f17648c4d4ad9672be2d648c5b8b334d1712f0a29f6519232ce25c5d8870b727e2ac4b9233dc698508731ee50c6147b9a63ac1cc6f8f32dcef1666497224605598725e3c9410a711b52ca796224453ca5852a82548a59392b6296b4b3a13f296c887194b29eb4b0a0df2c6c8969174db02c5415a475851a7e29664462d6961452d9d384bf0971661c26750f1de14e2d64492345c45c918ef272c29a603c9626990b2e4e5)
)
)
(k 8 20 0x13f0bb2cc166648da07face43db11435a45a5b33521d65b9590f319e2ee60c46d670b3a963ed433fc5b959664c50ef12213f22e718f7355e90a71662ecf082cc7196e3cc9710f0fb21e5b96b0bfad22c4f0992564c5344228810598d118aa28d4a1e1d964487ab256caf81bcf31de22e37caf8f321e6aa961de9ca6a2960345458045d8e21641d2945481d67dade2b2b48b7a460bb1aaa195912f1aa5650f067abe314ac97e48d3f06aa8656d3126a1a63446281be50cb12c2628589a27f8bb9691a234c1fead8ef0de628eb38457c8b8b3246166979aaa58ad9430ff52c56caf9a56c4784d8ac29c9ca0fb1911beb48e11823325a4c550c1beb3ab65642be6485ddb32b2708c1068992564f698aa583154b4d43bc43c43d4b1de3dde14e525)
)
)
)
)
)
)
)
)
(br 123
(br 145
(k 7 15 0x5ec0b2508d12e22ac26c43d392d650cc11aa15d32ea0953262519ba1563acb894a2821aa9f94b2d42726e94316a6685bd632fe2ce5dc5bcb93aea58204fa8b952cd9a723b6a98334ceade5fd4310f33a1b63ac5cae22a8d987599212e27c758cd16e6d8bb9aa9f8674b3a82519fa10f2f6ae82fc5b8b176c3547599228cfd16a9a82de36d4327252cb199a14329658ccd3f41fa5eccd57525)
(br 160
(k 8 15 0x679ba2c43f47990f3345c8d505b9ba354759390cd1aa798b79a650c43475ac62b82fc778f33f45c89893d1de66812e50cb31be6487f97e45cdd07e97e37c528b116a1ba668ef3840f3574519452c6bd8971de67851867ad6324a19aa3682cc6319e1ba10d37cb18953545dcbd8ef33c574e11e65b83266f9bb25e294598eb5bcbdb8a19a1aabb87b15629e79b663064f46a9710dd61425c5b96a1ba574368ef33cc920c59c51425ee58b1b263bd6f644b58ae96f072cc925c879d61634e5930374871d659897ac69fafe27e1ba4fd6310d3ad830d319237470b0a6d8f89991991462a4aea7a51575)
(k 9 18 0xa296ebf8b19452ee5854f17f2ac9f86e8fd1de1d653c5a9066043747e93f354c59752729785fca7a8a4e497897a7e708b592f1d60b7374b533c374324699fa28cdb0bf94f28a4fcdb1bb5dc3bc2cd3f2ac53c324d316667b3619e2ac9f860d4f2f25fcbb9b71d64344bca19632ee5acfd0c929e5acb516b4fda56bc1e6354cf0ff3744d8528cd1fe1e6d989b0f35dc6d0a797132414a385b914f2c664b0a0e32949a836992bb84f4ab0a13245c8bf4fc1766d8d50ab3245f9ba7e913011e5d8d33245c8bf3f44a85c8ff1c636d0d0c917e6e9d60c114a2c4688bf17286886a4a21a2e53d0bf1c22c45c9fa13524a608e12849108d16f29e2e45f87189a9a6bb9fa0c93f46092f06d976a189c8bba86ac9baa283cc3453522e27e648ff1029e8970cd0e14d4408409927e8678ff2b26e96aa58c19672ee1ba36ea1b4a5d44c48697727ab18324eb0baa6a528a29fe1d63eca9ab225e928868dd16a3341e64d4a516729e5dcc916f1f66d9253f49705c4c08e3294bb9fa33c4bc6494f3ac3f5451543f4b39b324a4d47f99d27ac487087d434d77324fd19a77a96c880daae9755dc9793f2a62a6b7828c5b9fe3bc698b092f1466781acae9ba708a593f29e6a827ce13f45fca78d314f272518a5aea44c870699fa4e46792f22622b4a10d36c6e46e9453221465ec5746d1b6bf8d2aea6a86d8cf2ba34c668e149416ed297b4bc1ba5f8d33f56301ec33b1620cdd0c116a1363165b8a53745eccd3fc13f2045d8d30b7344549ba3045883f4dd26a2a4588f26d8204979ba494cf2cc29ed299330212a59d531a63bc718a28c11de4d42fc779fa3546d0b785f2c653cfd1461fa58d2f0fd354db13d25e515753250f)
)
)
(br 139
(br 145
(k 7 18 0x4b8bf1aa2ac29e3596e0d299333aa095b0c9a9e2fcb7a967e97514b1526056105857f3f5392866d80a93945bd952fe7e94336c6a9ba19d3545b94f33c608518dd2c2304a19fe0c499b2b664d4f0bf6bc7fa965ec159694154ac90e698b35bcf314f0ff1a6bd86e8d543ce3)
(br 175
(k 6 14 0x26ca990638d8b10e76c52d1329e1fa778a99431c6302438a994326c46d4f2261cab196e1be1af32e6f8bf21c708989131b958ca50a527253cb691338dd71430d516e384d31c62865b4b19be9a86f86fa8638cff)
(br 160
(k 8 17 0x2cc8994f1de28633c798bd8778cf21eb7936069bb6b798321c306b79932d2a79131310b6a625a4df19e295632dc1363745c8c642c15239497ac62365ed432dc29e318cd8dd11b3848594a67833ce51fa0a52161b4df3748114f16344cba88734dd701fc2f8f32cd6f17e50ca58b38c99c30a75bcdf99717c236b7b065fc59d4b286c5834c798dd2d2b79432b64d82fc56cb68a56948737621e85a9e29e5fc6d4bf87e87e97f435912dac98b89972ea60c37486afeb4897886afeadac616325e6f8d30ae9beb394f44cdb0575b52725b486ac618a374b30559be2366da8614b14b434cd14b1be628b53ccff)
(k 9 20 0x1e64bc37d63236191316b18e353c0892ea7f8db56cb797705197e33a344b687192a6a8c127a16f5c4c516aa28728e328aac85fcc89752ba2ee7ea8a565350e11aa3fc718ef2ba19aaca720df19a3f4728cf071b2679c5f62c778514629be3947793658d53018a7ea8a394db0c519a36cef0d52c246ce353d0f0a29b62de305592f65ac438ac935166bb87097b26c5dd631af08759d5316b2b22dc708db53c11a3f45aa8a56410e6f91b1132622dc3955928ab797b4f458c8d8b72b26bd4305f8db6b48995953c384a18a294329eacaeeb49a62ba12f3064f5b11b9564b897f514564b095d4e426ca298b2c6a983553153c2de4f42e2a2aa626c439be2b22dcd31452ba204ac8c138c37c5b86b1367fb5e1c237c55816f20cdf26c3e88711325e7096e0a18a128a5b9be0cd37c6899e2e84bc8d99e2ac62c708872dc8109790b51437c8d8fd4f4a794a28a4f44348da86304db071a7a50cff05f87d19a33c6a85f2263fc529be53c31653db532e615632242fe0d69e9be54c714ce8c12eea194f16313d2865ecdf18297ab2b48b594313d17e8d8891132866f8362b38d32d6a295b29e87b3619d32e16eb68549faa289eb0228a28aa995958c0ec21a5b9421426d86f9433fc528358d331250cd1145286708cb94306b28a46d632244bccb8e1286acad2c89ba0609be33d6f2266dc334868cf1baa783f4609de1aa08a25cd31c244cf30678a52b6515132c66fa6a22660c3589a99e2ac4d4bb0b39be3f4868e134dd709713650ced825e2d264cfd53db51b741ac895b14f61421ec2adeb182f8ef17e6f83f4668709a62fd4f5e4326a78dd3b6b385191b3ae172334c18bf7546896f19359c8736c3046e850d4f2de6d8b78dd37c434a29533cd590e118a21c6f8608e119a3445a9e60c546c608df58c37d433fd4b)
)
)
)
(br 179
(br 127
(k 8 17 0x519231a23cc7181fc519f652c6e8518bb10227d0f1a26f85643755d66c3946ea826443cd232865983046f9432469f95d42c1fc5d9912360dd33a4949c92f64c3126d9b31ca2ecb31392ea71a1e1ba28c5d8e548c42ca295d2725bc4591b2fc3cc918e30c11ba514668b550d4b02ecdf2727193f30650c5f91b57c870bb11b1b62ecb30c519e4bc374c12da21e57cd137c1fc5da1623811e6790e27c5f8708cf1b648cbb10f38c116798e3143374c91231c650d0b15c3ecaf8dd21e1be2e4609c60459e6a59412be43c9199e0a73ec879b61824bc7991b2fc28a2d4e32ec67)
(k 9 18 0x92a965143cca2ade0679f648ca191b0cf3cc870f330616b354928f333d4f2ee9f85f8a30d996b384cf1ca48c159374d31ca2fc9185ac529c23949199e1db3fa5d83d9832fc609b619e354ba8c138c8703745093e0dca09b619b28254cdb21c0fd142354c894121cdb6cc89834c5190e9197709a8a514e44c439aa494cf2cc27c28c5d9b32266d828c248fb36cb305090e3ec709a615f2da46c870861fc609c605190e53c899b619a14a6a8c138c8f06da9e1b6d997e14b21cbb8c133c53c479b3161236718cf25cc913f3625bcc094514504a99b514d562c64cc097b0a0aba6c4c094521cbab660dd26269a9e28219362d4529e604ba94629e2ea4fce330457470a4a85a1e05f79c8589714e39414687842c51a1e708fb33c1c27d97e0514a08a116f37464d912cc1ba1e46cddb1644ca79b62827989f9752f646c5fabe978a58628fb282604a59750c157cd316f29646d4314b28c46ca590f3d2564b59c619366c8d8c98d326246c64d452ba87843c798cf5bd410c913f1821fcc99b631267a961f646caeabea7867897b2621e57d5d033c62a8a7d8ba98113128a5055d43c34ccd94315b37e79a962861a250d4b0bf504afa7e43b660af94f27c53ccf1452de858e1067a9666cf32944f4a094b19b0a31e634d4b2a6514a799e37a19cc1033d4b3363edb912f5058536c42c28a4f8cf43cc8ad61b943cc299b5658b17506495937452a8a53c1aa192354529bac98bfaba5d5410aea1eaf83249a99e312a98528c93cd4b44cdf)
)
(br 187
(k 9 14 0x919c657ca08bb08f1c248c629d61f6374898cd0dd26aa5816eb499b2be9e88d8f314ea5a7e678868e52de3660e11ba2cd1b2dc679f60c52ea57cc90b518a394cf3ac12e679593cd2f025cab38c52c25cf333c3943349c92538c7097619e304798d10cf2465d85585a92e18252cbb146718e224a1ca8693d12319e28ccd10d3842be608c515628c668cf375630eb14a0dd3ad410cf24a4fcb59f62c63cc6e8a348cb307d98a48cba95f15d4949e83e8e12d46685b46e8a516a25e929d6296718f325cc93fc0c91fe21ca30a7b26384831762ccfb0c910e18215f3746299221c226628c11764796e16e26a0d660cb73fcb33ac1667289e8b73241ba5b887156709a60bb304254d509a92e598669c206a3ac518c12da5848d9921451924f4a59565d469cdbabe48c8738c34c58c5d84f0da27c830ff1f65985989738c44c7284b93927e71858cb710e5b4719352cd7f09f0fe20c57c8717ccf43c3f43887e8cd25c438708cd0a594667a8219a1fa3354b3242ac64871af63f55f13d064a965d4c514b2ba4f4e51fa7d8b59350fd1822acc90fd3ccd30870cd1fa2dcc943cef)
(br 203
(br 67
(k 8 18 0x628cd3fc3f471a9e1be3ac7ea5e2dc16e2ac4786a94e284629be2cc12e46c9f9fe2dca79b614677a822d458c758a0ade06d37c6da9e0a19fe6d8eb4fc979ba0306a28f336638cdf64d4f286026d9337d4f1de6dd531b32a6bf8979531de758c489705c9b3162314df16ea78b358c0630a6b19be3ac798b325e3bca7a7e7d806694e7f9532365583fc2ad5310c299f644c3185d46693d2deb49366f85284789b2dc9f8588c127c16e7f8df1f6539d63bc236759c6af836c28a335692826146e93137d4f03f4df3255f0af94e5b9a61d61913446e9751ca334719fe34d23)
(br 91
(k 8 19 0x23cfb1d6b196b1235bc3ac918e31431c63344d5130ff4f4df57c644ac96f23633444c6d8cd18526211342c3f8fb6bc3146d9d6b18102308e351460b261fa2c4ac8db5bcdf53c216ef9b32de5a40975a4529af26248d635049a857525102ac85bcecac65fc7f90b2ea1ba2cd835149c8306b4aba2c61461fd132eaa2898a6a316ac870a72b58a28b1b221825156b0db48c3ec37c8314ec18ff15d191515fd0c8868b0644d452b23344a971182d28c18d51fe34cac8e218a648418d324a0e1be641b065650b53c20c4d9131a61d634d3d27212e3854157d0f0a306d8b35bc51a1e46caf88595f2a67d8a188b23628cff03258154c0b48c246cdf3ec7f8a764d4f053c8321e54caf9be89850c519f623c50ca98fb2cceb4bc58c384ff1be3ac2cc2b90b09648c55a1e21e538324919d6af864d0f23606e94158cbda166f8f320c64cbd9832be71a7e2165ecb793f192504798b594628aa9841abe38cef)
(k 9 20 0x4f828a629352861252866da9eb19390e32b67586da360db504759235bcff046cab21644c4f9beaf84f8ff2be15f3fca7b069f86885285188b324559be3cc2346e9d62d429e50cdf27e3acfb0fd1fe3ed910b496d3065d4df1e650c17d3f1435bd412be9789f94f0ad9b32b29795f0b327cdf0979b62826a8d139416636c558628cd5b4df1ca0b337cd12727f824a7f9b62ac4f92f12f4fcfb17f29e216d395f38c3145891b24a4bc9c9d6878698518af9a6a083fd4f2a67d86d8b115657c64a1e77885836c66a8248c7d850c759be48c71abe7f84f90b2be14125c609233fd4f07d9413fc1c67f8709d6af9234fc27e46c334a31367f8ab1a626a6a923060ac628c17cd316638d0b43c2a6564a19130f36cc46d4f0971160fe7d90f3fc409be11b3744fcfb36d2f13f0cd27ea08d310b43cef29c3ae0898fb25d4f27c19a3142c428cc51a26492e14a18a649ba13ed78ab14f1d629cfb4bc4d44b855992384714628b194e85abe6f814536d4f2724fcb793e28a3ac6d93f4bc9195f12f0e31a68594e8784a85a84bcb343c919a209f8fe598ab3146687d91b1d66d83f8558868cd26a5994337c2cca18979be6e8e50b7a865049a9e64e458c7d9231ba3245a8c53ac1b6218eb38c973fc4700c658ad23ecdb2162e438c504ad8868cd1fa588ab36c3f4719391d691a1e3cc37c75abe06f8a536c91a9e10b2866dac69f843c224388530be18a509622d25c9be2ad2f0459c63142f8a31360b1946629b67f819218cdb2c45c8628c92acef0898ef57cd315c57c15f29c59a1e38d0b2463842166f8879c2b78ba91b1fa504db0d510b29c91a9e3cc14eb194f1e63ad3f043c54ca190b12cdf23628279b1614e42c79a2613ea78eb4bc14e27d0f2be1e6a08d33bc67)
)
)
(br 91
(k 9 18 0x1532d61e69f87da5e1a343d5f0b7aa660cd29932f61fa192a18649662fc51a5e1924bcbc88957c36c719431e634691860ce30c648d5f4fc33c6d8a33bceb036c728ef1d638471afe9f875a5e1d65ad43032485a1ebfaa61fa4bcc897910f24638d7f57c4f57b6cc2fe5ec919d664c8d891a1e2f61bf3cc5fd431b148ceb10f46c77ade21e14e919414fc0c93ac8da8610e5fcbd9c6af9fe0fe33c7e85fd232be18ca19d60519e519a9c925286bf87587f28ab78919434fcff06e86d8a33065f9d61d62d25f9fe42cafa5eb184bcaf96f376d1833cc09631c6bf8a29df262b7b223461fac8b1219e1465e4b1b222f2ac828cc92c697b26a782feb798b5140ff4f56f56460c418d32169c8c296d2c63be304ec9852de58c58c3acb3176d78a35fd5317f24a58c7e95d0dd2365fd450ff30698a9e06db065ecb31069f8b893f10f1de3fccd0778c620c3acbd9c69e8d79315d427a8791b29e89abe1350eb514ac8ff5bc27abf8a7262b1860cd7a8a4c54f16f2c646ca18b1a9eafb222722ea575531de306644d99351bf3261bec190b5154f0ff50c4e46dc62d632f638d3d19153ca1abe7d83ad6f04b14eaf8c196f53c2cd3f17134644ccf0810fb254cea162ea2feef8afb3a514ff05d985226af94329e4fdb3505a7)
(br 211
(br 67
(k 8 15 0xe519a52c508b533c434e128221e5d443c5a8eb57c548538e33f417e4b8dd1c6858719de384a517f3cc2be6f8bf1251ba38ccf27e0ef2bead8bb1c633db3324344728e10e137429e6e44fcc492e878979922fea0838d431c2a58da0b7b0a6045fcfb4bc4fca099a6ec3cca1a96628a09451f652cadaea1bb3ac318a593d272494e32361d6a1abe7f853d3f0dd17e1933447e83509ea78a18f34fd4b0694c8afea294f14f17ea5860cb34fd0f36c33a335a51ba384878d316f2f2664c8ada0a7b065fcff50d59)
(br 51
(k 8 17 0x1fe9f9630cf17ea78678e110b09733c9794a2c6216b78899a553d352b21367f8a29a536c2fea993f2c65145fda51813266954f70d0f0fb14e12e6d87194317e7f83846da1eac9ba10b53c7d9a625e21e678a19fe3cdaf0c991b4bc2d54f09eaa62de3fc9796325ca7a1ec8825ca19fe58c8982ec6d8df0f65389f19e3cd3f06f9432367f87e9e6a78678db1e618b3067e94325d2f52c33c5bc3747e93d58cd18878eb54c2c667b665282fe3ecdf272678ef1c29a84e49f9430c6b19feaf8374759b31aa384a50dd0c6384799433fd41)
(br 43
(k 7 14 0x37d0d1ca3661ba37d5f0cd3bc3945c86f9ba8594a21a10d57ca52c43ac6f93e2be42cd504582c697a16519be10f27c679b33ac698e31de648f30b114a2ec5f8394c999e0c5192a5939614434eb1634fd0f1a61762fc859ba17e7d9b61d607ea8a5756f17f58c18a6d90b53d0f02c45fa9e33cdb2a6a58f310f0eb17e6f9432723f46aabe9a89793f0344648bb36d3543d59)
(br 35
(k 8 16 0x42cdf17e2169781d64183847b204cf0928e52050b6cc798262ce8c12c47084d8b31826785bcb329e50c7193e16633c5f9027f853d530cf3cc85843cdf24a4e49e9433fc42ca78ff2c6bf8ef1f619e2fe50d31153296c2abe9a83745bd9d1827f8d50e11023546e8bf4bc5fcb794f3cd590a30cf1633fc58d2f52cdb08d86dac6a785fcc1a8a5d49c9434bc66cbfa7e09b226a282169aade1fa97aa62fe25e5fd4558c60c2de9a95927c7fa9e2c660cbf9b32b29fa1e34c3fc0cf2b660cdf36c50cff53c1fa62cdb08a33c798ff286978a19b34fc53c4d4cf1e61162ecff1c425e678298bb3fd6352c14a18d0b0a51ca6787b1e62725b45b4858632cc798ef2867fa8222675c3ac5d8a58c954c75c648588bf3ace310d236374b0a266792f0c59c626cd50df1c685852ce32862fcff57c97)
(br 27
(k 8 20 0xbc97b2fe9f92f0cf2daa787194f0d299d344728cd294514dc95333c5d49784a9134d4ac9aa18a4fce10c50cd1fa2cca10ca6d83555333a58c9f94517f2c25b5a518534aa7b868787f82ed0f17e6a8cf6bc19e4fd4f28628a4f4a793f43d9b12f29e13554ca294f0b358d0f6443145a8cd1aa2a6718fd3244bca797f0db27254c54d2f22614f3fca994e5650f0aca1ed7829c898e343d9b14f0514fd30258cc492e87b226e8374ce94e2fc0a733c7d8b91922fcdb1892c250cff1e6a78a98db1fe16a29d4f43c14e6d8bf19e3cd3f0fd1fe3346e96303add71e66ccfd2864ba5ea583949794e2164c4b194f09e8e30c658ccf1c2d994a1c62ec5f92f19e12cd999221e2fe4f49293933c2fcc91c29a85d85d4668e12967194e2fca19feaf8668bf0599fe25c2599e3cc708319aa16625c7585c8cd3fc810eb19a3f46f8d51e6648294649fe42c5f8f36cd41)
(k 9 22 0x6fabe679531fa3843ec5995317697854ca789e22c5da160c11e62cc51b6e11a2046dcaf8f62f8ae8811ba1fc62896096eb83d8eb1660b8408cf2163cc8f0b31e64f9fe29e33c254ef8c119ea987f867a9e58d4b0df09892537c6a97f272678ef0df3fd5f067abe7da6a1fe4bca990b1e60ec1c6299431664bc3850b1e63fb6613f16f67443ca58dd304ff1aa29e44c7fa5e2de53cf356428c13e33d4f27e0fe58ca1a5ea59b617e1432367f88d92519a67a9e3f43947586d8631e67e9434bc3f53f02fea29fe33c6d98a2729a90d02ccff13e4bd6f12f29c4d5830a733c3546289f42cdf11b18a23c978d52167289a9752723069f94b38c4bc7293f066a9e719fa14f27c9f9b33bd0f09f21614a6785f83f50f14e978cf36c2165fcc8a8a4e438d3f1431c6a59fe3165b4a18d5564dd06d99e698b186daa614323658cff0fe54c6a85f8db33c58d0b53c6cc6cce9aa660c1fc6798352ca1a5e1fe3a65e5633365fd3f3ec06e99e2ec6304327c2f94a1be19e758d312c21a3546499ed9889853ca592537c9c99e35535018d4b27e719433fd5f037cc91de85858c3750b294cf0f63cc27242cb6ac60dd5b4858632cca18f33fd4125c27e43ccf0f63cc1a66f8fb1de42c87a6a1ba43c384679461be3ecf30c150c599fe0f34bc7d87fa7e43d5908781be2991b33c4b57cc1870aa619e6cd2f05d94a1f69aa16eb851833c6ea9e4fc97a966d860d4f2865fcb193f0eb0cf44c7f8a290b19e29d630db1d6a78b1a7e878798d51fa334b509b0761fcbf08f1662fc7793f3245646d93f014d0b0c6eb82fd4527e7f95943cdd0db34c11b0a314e34c8d9be43c5fa9e6d8b79433fca98f30a79833166ccfd2c63fca1a5e1f62fc678df1e69fa960e542c798a18a794b614b198b15d2de27297afe5d4ff10b0dd14a394cf75d410458eb10f3946e8ef33c3d8418ef27c6a86f8d342c3ac319433fd5f25c27)
)
)
)
)
)
(k 7 13 0x2864f4a09d628c5d8c18cf0cf5fd3f2a60faa822c6a58304d11ba919feb78d990b24610d2ba3346e98227a50d252367fabe2be48c2be5fce31462ccb79fe0cf1febf866cbf90e79d5f6cc14627e599fe146679d68786d9930a59e628cff0394ff14a438439b6759de2d23ce5e59334612e43d7f0db2163fc3fd431e63f834c688b519a9291b1623547992a34a30a1e65e50d52c6e8cd0ff1d63cd593054f)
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
(br 185
(br 119
(k 9 16 0x1432a61c2468c90e12f63ad7d18b2b27b425ed699951433c438db16e16b0e22e8b7216608cea721691d643d4b0cb86d664bca7e92aba0eb21e4fca9939574ea87d8bb98b46cd48aca724bc5b8c15148d1393da332a29a55b424aa58c72de14b33c3cd5b0a58ba60aba272b68928f32de386182a29a63245d90f2353531418a2e4f30971ee648468b918a3245f98626a6a4b682dc4b84b62c62db31d44c87b8a590f4d4a51860c114a558494c58e626c4d4174c89522ec7d1870e615ca525c0dab48a91a6614a71866482942f92e34cb10c294a3726145b8e62b66198a6d85bc9f9ee19730a3045b8f70bc23657ca59430f64b9926d836c2f2ee31c64986759fa2ba05e57464b3a19240897ada754574b68ca0ce6acb49432940fe6d8bb9621066198a18e29c6995f2ee030d9720d2f0c321e3f451aee5bc3f4bdb0ea585a4c3a9631d530a599e305390a321e0c717e36cf30f61af664c13241e62ed775e53f494cd)
(br 117
(k 9 17 0x13d3845c84e41ec4e4b7494495872b67096a0e12d49511a27a6495d28a15d2eaa293129619e50c2d25e55d4946cd4b4fcaf8a29593fc5157d08794e21e3fc5b92a4698a2963fc6294127e29631c699592a69283dc5b95f36d430638b72a63fd2528670a1a2a648c254a2826c64b8643491982b7977063cc11466d86d96e9f81258938411a5babe30c29c5a8c309eabe3126296e07b92a2a4af96e564a587b8c736c619827f82de7dd3f2dc3383154527a4b8a70b731c1451746296f60ca099127a7fa360d294b14a2ccc32461a531e26cb736d0f12331c16e2c6638bb03308a63cc109528cdb3dd3937404c992798236418de6d98e1bf17e6d94e0c11626d8c918a5b8b782baa293f60cc90bf14b0b2574c299234cf307998f5bd5301d479985574a99433252303e8531c237545026ccd8de199821660a320c599929f81bcb71e6c383787f63c06a294dd24628603cc927e63d7f36cf7058cc736c17e648330a65babe30cfd)
(br 110
(br 127
(k 8 15 0x1a533218e30d2f2961991994fcb4a86332a296e15930ab49455fc332a29695ac2ee654b6a7e56450cc3a966340835ac2a4124d19b62cc61a5ecca8a1a3166518f799e0a317436e694d1b32644a931c146634db16631ccd46c063a5e3dcc8a86565a502e8c525d450a28ba5496ece81d534a2d44096e12a5198e04198e4a8a51666d8b18a330d430c32be9e865d3f56c2d461a96c486384fda531a5bc63427e58e0133ab68c6bb2cc831a5b8c32545ab122de66486ad2a186d96b236ad8b4ab21b61b63696f046b3254a8a52cc1)
(br 123
(k 8 17 0x8331c898979362945a82f9a60ba3b2074d29020872dc6982045f0e621c5d08330425e5b8c11a64c92a03096e1742f87310e58cc71660b313263c6d0fa03d50c9510e608ea02643f90e4a8751366088a3120e258cfd18916e9783f92350c0f25b8612ec4b8cd294db10d2da2a41a53aaa296e2c63342faf61a51c4a94bc33aa283a8a3045305b90b6a8ab5a860435436e4ae8418b70be25c519022ba2047d1d4669fa1853f4a53240b507a254b7026cb710636cbb07a52d2f1c41525bd43296c4836cc703c8511a64a8a52dc5d8cd4e4664c8836cb325e1bc5742c96e3247519a1f42c65b96a14b614a53f4e1069966204ae8a51a50971992048694a2a4b716a1892d4c993928ccf)
(k 9 19 0xb72ce564564c28b306285d3125189936c30ca50bf93d36c5496e10e1fc5398f2a618634c638db2262a4b7385390a99450fa384b71392966da360ae03d2943e9762a45381826490b166192304bb29c3125185194e6d82d49921c31e9c842d8b18aa2825459881152a295f1872d2a9a1e0b38c5514a195f2ed7b13d2a65145485158b2be314bb5bc3245495f46cb73ec2ce5b8b1a3642cc74bc2a61669794b43c5745491310f28a31444cb515202b976318b33ed2f2dc25e326574b72625a50f5ac2042d50f139314314db28c16e21d9731e13925e63afe5dc2dd6f153177166a582dca909b25c15cbb4bcfb46c2de58d2f16725e9cabe678678314a30a336c4bccb8a72dd0f0b596731c18228cb195f31cdb0608a336d0f0873842cc2992f0bb94b18e38a36679f69f81362ccd31b6314710b38490fe698504db31c5496e8b832462a5e25c3142a4518bb19a29462a3642cc28408751361326285d94a879b60a590242cfb2c62cc0c113234a3247b14657cdb25d0f30c21a5d81022a56336c598c946c174bd86d85d3aa2a462a8a5743ec36d4554c9ca1e0c34f4152a2a5e8596e1a50fa0da31545163332615690bfa8659ca2ade8582045d081294294c50574b69631d4204a536ce2a7a14a1b6d28b31c29ca1e638d499116e1869e8ae8b34e4d316f2c654ca1858cc70970b2204cd09c9432c66394b1823a858d4128652cc536c58ca188d9931532965aade16ed789e94319a36d5f05ba7a8786694b314d345c16619726ce396307d12e28cb19f646cc703998e2cd6714e2dcdb4fcfd)
)
)
(br 109
(k 9 19 0x286644199154ba98526a608e14f4be83d8e88332dc5d8610aead64c8518ff18e34caf9353242ec0fb3dc6384f0c22ed432b626212f4c56954ca59825283dc9924a0ba6e44f45d94b294c12e45886389294b294249c28687b8a098e0b33461ac4d8399ee4b89193f1525384b8a715604b8be48c8126a1a8558da6399203f96643cd32b64fc5484486d31c65c56c559230730c389b174519529f98e0518ba2ad2f1865385a4918b31cc097052654b3246c58be0fa48d633dcc91d44d48686d1a324a1ac8686189296d3524098e29c434f7324156174c914616e5d8fa58829c7b9760e22dc0a64da1e6384bc3988d8990f64bd0f25c6143f93f29c0be4b9ee21a26a3e8654d48c21c4298fe63992528328c716e15435abca6a05d12e7b82585d136639923526b452c9ea1a21ac4887a6a4c83f8bf296184ea8755432a652d0d16308b8ca31d0f4d4a512535234a6e43292505d312b68c4a7a549ad07f1220e630cb198e45c6d0bc93d43d351d4c13f44d41e63689c8f32de9a9a55b45b4b4a8a0d9a4a9f8a593f0fe33cf3574494878b70a594697850cc714634cf343411b056388da1cc4fc679462ece106192e14a538c710d2dc56c5a4ada8a1693c24ba9687828cae9932b6a085198b52ca1a2e10f25c1c4bc98e1f6b18a716e9f9fa6286352512521e4fc8b91b27251863452ca33fc65cc3a5e59c8b8d30549433244fd2331cf30ab0929c2324490c71742ac2e8a5304f70588a51fc46d5f07b23628d0f11b16934664cada1e97835a7e053162598ab1822940be61c4d8ba14a6092e7b82163989b34a146b190230c558c5081294c70c52d266419462952574a73f4cd)
(k 8 19 0x62a96334a1a2e56c3f46685ec4e4ce9855f49aa965ac335592828b95b2fc6382347e8cd0fe608564c119ab482dcac9827b84d97eb78334a99414345a92533c4f4714be831c7bada92945139322744c49694f4b5018ecc9c55b452d7d143296d696a4f40ad9462dccf2d479a6a3247d030a755394f4b5254ae88d05a8ff11633c46c7990b2ba2debe98e45c6d176628a595d16e19d3fc754d28e28cf28d2f1a63cc710f32a61a6a1b120d350c8795b2b24d4a995d0c397ea5a4a86861c62a1a21e34c18e294c91a6798518ad9592867f90b186192798f692863cbc8d32162950f1ee4f53933414e5dcb396f11746cbf052a824bc4184f5772b6af98e2dc52c16e46cb35bc5f95f34c2ee57cbf1862362cc5196e7d831cb6a8a1a6ad861a968788b8f31252ac5f8648d317e5b8638614c71923346d1022dca53dc5dc30abb85f3dc8787990f31c17e7b8f321e29c5bb6e57d3f3f4e1)
)
)
)
)
(br 199
(br 110
(br 141
(k 8 16 0x71b2e0f19132cc629b657c2cc4d8378d311c515972dc33a1e1b63ad4f011ca79131462ccdb0a932418a325533ecb74bc53ca186316638c176978c28439c63ad0f18a6d92e0b78e134c608bb1365b85b85d19a3045d8b518a2949706088719a4b8b72f671a2e18229e50c50d5f16615c6296e334304304518cd174558c536cff0a90cd18a7f8990bb1562dc1143a9021b4c937c3846d85490e2726684f58907b4e44c825d972ee2644f4b76cc22ec4939132ad96a3aa2be5a86fa7a44c6d8cd29419127e36ca5b3a2d5993aa11366539514cf)
(br 152
(k 6 14 0x5152f01be858db2ec62a5eb4981054d6327e9798126404fa9ed698d14535ed4a5e604c115f28ace81b62958d0da8681d6b1a9e37c42d53755890c89892a43350d5ac176c48ea981644b189f9631beaf91724650543)
(br 64
(k 8 16 0x5ab5225e4c8e2a8605d8df16ecc87a1e427e2b6d49c227a34cb72d4648325990ce0a33246d0f22d4750468d48ba0be9eb32295453f43343c94314b286334950a58a18a32fa2e8c392a33d995159d0a29bd0c93e2514fd6a46343f454a8ace8a582d47133a50d997654106d0f72d45142d6c58a537c5bb3a33a27a0343c94a6b41b43c8ea193664b50d3192c29fab485a92f1452fa52c51543675590a196a25445c1d63ec5192a22e42cb54bc7c4528db3f46f97633d89)
(k 9 20 0x599bea2851a9605bb324a94550c4bc33aa29be4c8a194514513f564a994b0b7302a192a2d4c117d2011a5402174b519a2b262ada7642cc36b3a1c22ddad0b50a1ba622e5ab9a1f61464fc67674950b518a54a7218a4fc549450a309b324628858a909b0ea6d83a98a804c105a8c51d6ec9321452963d88713f2dc4c8b36752f09f94b604a08714c51663245a932296604c10eb0a5634665456754319910f09b3244f84d96e6289909b1822dc338ea2d436cc286d8b74347194a7e807e98a1d4870bec283a93618a249b627c254669fe0fb3145a99e0a19b6608cf11418a6d8cf08a1b4990678ff1644a94a9c80c91363d88716e27c338ba62818a5b8ce4a82a4b72d428a9c99e042cb68f650cdb3041366099233c450c516a1922f87d0b51b4869322726742dcb18e31be11430a1a254a5784971170f719d2865ba5e18a1d4df0c919e3dc308d307518a6f9320be3344d857cb7136648f70b70ea6d9820eb1762a47b8d32dc3dc35ec0ace2dc59c7b9526781845287930a2a43a96e15cdb0b307b8df664aca8a2d5174e40e314342c9c92a1d45989921a5b89f11725e3ac16e6284514a4d87e81ea5ec29b61be25e50ceb1c63dcc90e30a31ee3ec52a726792e1660c925c339173040d66d86f99e324324eb1c23343842d0fa3689c99d1fa74419a33a5292e23599164604ce8c29fa19a60a1a14b961a61ee43c1b44a9826d8469fe3846148687b8a793912f50c59c9eabe6092a5b82545496e3fcb514a0df42c4682dc3e96a7083e84b87f0e2528451c26d97616a23405b92e27c9b10f22e439b642c36cb79fe2945d12f0d29b62dcff22e4a98a2961b45482e99d05d6641325aa7a6153933d89)
)
)
)
(br 102
(k 9 20 0x5e53f03693f28cca891a9e54ca18c8abe2d56d0fa0d32823688d83695f1543e91a2b6b4b3a0ba0df21e2fc6989f25c8d8f30a314a69cef1b4c50db1e60c95b4ef12e0f246c778ab3145a9520b793f6ec4fcde9a55b42d2ad94327e2b652b3acc90207b8fa708b101621649b11e6d92e16269cef315ad06b4c09af316765e139aac8366674deace804ebbc261ce6ab64fcc892f00db59cc5bc229e62dcd6b40df1b6de8fd1742288d2a58103dc778b2de83f44a992114368816b57910f2f2ce81fa43c7b956ea8951771b6c39536442ee77854c4d9c231465cdb1ee3bd0f12f1e6bd88d96acca962962869f95b57c16743c538f736d2306d83cdbb66400881097b2ea9a9606f9fa3dcbdb3218a4aa7eb4a4a1923fc708db0fd117056d172825f46d154df16d3cc7b838cfd1e63dc6981fa6749c9623246d37c5047eb2a4b83cc9f9c636c7f8b68adaf650cdf46d9907e9c657c6d80aab4a4a4e44508d9c615caf8b49b64abd24c41fa49471895324644448fd384a90a18504db3f4be8ff0879b67bb325641bb664db5a4709029e8718f31ee1e6a588ba860db19e3847f12a1e42ce3dc8b9be384a18d622e3dc89b760ea94a27ccea823dc978674fd332a5853a7e1faa7b0e28227e518649fab6b9603049b16211452a2e2a62cc51a1e3fc2942c49b3dc679b619e3243048714a2a44f8b337c6746089510f174588a50db3f4e325c195195154329fa1953f5255a419d376834db3f5411432960ca7eb52408b495f2863cc43c57d69302609754c50d)
(br 90
(k 7 17 0x1fe43d390fb19e644af853d4b272be8879a69294515930234c6040ff52cbeb523695f17656469a721851b5894f40da2963ec298b36ccad95f49456c5ba6a3e87b8eb0a916e14ac595f26a5f9fa70813d22ea58fd272799a62be43cbe94b14b1e62dc4ba7a3f4e330415b132152a299e75859c79a4a514759c23f4c5)
(br 98
(k 9 19 0x27e3d254b7a6640f62ac67baa1d4ce8af94f6b4f69592f20ba565991b418114f66433c79952a587795f4e46d5f43ac282d68ce9413da5640cf7859d1671de50539664baafa36816d844a0b322e8ba992744a912aa280589466789f14aa58fb07f8cf43c2c6369f6b69be14a64821c3c8136589be3046d33c858c934c08b9d52f6a594f5f46d3cc33c1de8bafa70a6a1463ac4c9391a61672da9c9ed1176746d07f9d63846092a29e0921822f643d891b46249f37c988a58a321e7783045f58937c77baa35e72c5f4879de4c5454d40c0afad68952d20b91362ebaa36a4a46843ca307d94133c64869498ad2504b79532ea2a672c29a9650cdb10f1412968994327c33c21c10992549be08b92e3046788d06d12e649be69829e4fc1fc9f5a42d2358a330aa59be22e624a796919e699e608712a5f4a08a1b52226c49590a59e6b48aa0c0b0a27e6794e33a564971b42964c4f313f50cc4b4a07fa8643cdb1622dc798cf262ba9d60a58496959d1810da06d1add549437c5db1270a1a11602e87526c2a92e28c5e479033244db0c489736c798eb34c09b1d63249705f8a337c8b122c1967145286ba86f8339d62440bf36c6991725c9b6b46d1a9010e4b8bb1745286d36c778d31beb4b0a192068cfb28ca19b64b9230528d49232ea5bca192e6da2e22e2c46490f34c37ca593f3cc25c5b93f3ac4fd8943410e6140f61e43288f1231be6947525c9b1226d8778c29d61be2fc3a91b26cc92a4fd)
(k 9 23 0x52c1b411a599221e49e97e2dc2a63bca19be19e7589509e92a1b4db304614878792c4254b90ea91a13537d3d3240da6f8bb2623da694989696743aa6fa4a04a4947b4d29d54d415f7b4be8e697d7543ad693022e93d34a2a89f843c554bcb393d08b8f34f47bb4ac4871a62608438c905ac438973244c9821cb12e3254b3cce30ff0d3286b587b95f286649b61a636ceb2540b492e368250aa6f89a9432ec928634b492e13c5d89f9695ac8786d15f13d3121546d17625cdf0f717e59ccf15f1692be58d3d0b72bea785d96350ca59b614b36c358e319e759825289283acb48af8c48da529be2542dc2ec7594a52cdb04d4cf06d3cc8d34cc12e41b451962034c9eb1221c551243a81e8bb8cf1b525028cbf1e636c7586d1a69292a0409892ec550da3244883c891494a53850d0205852945194121e08d1be5d89b1d61b4434469460d49ee42cb316e0f72a4b487c4a92d23a9b61462d29f9852b66f828c549853dc2ec5182e9525b9d640852854c9b0fa29453a1e48c43cb310f2ec5b8f70df136124598b71ee7989287d12f2dcaf8f714a7592e13f2be53ceb0599631466d8b743c79a360a912ea59a70bb18c69cbba8618552c8d9e67799229e718379170520da434a50eb1c6176528b146c36c6f92e12e7797e09e90d2cc811771d662413621cf718945c8d9663a83dc7589b72ca78df0a725c8d8ef32443425c8d8ef0aa3a837c759022346d0c491b1b44690d384b134c28c09f37c972361d61d63e9022863ccef3243bc529c61e62dc3cd8913d2048d8ef34cb916315225c29ea58973cc2d23aa054a525c52c9905a4a50ba9eb1204f9ee528751b413d694438ea549b605498521aa58bf16e6d9d60db1531e67783e92e548494974349a9921171ee278494ef6b433a4f4f31c69a864a1a614d3304fd)
)
)
)
)
(br 213
(br 110
(br 156
(k 8 14 0x17d2d4ac8c512a12a604629b623630cb704d95b1466d8cf16e2e8368953841fe618b516e1fe30c6fab63a8c28950c51c23f59950437c6085a9322da7b82945b96a19e1e8b208ac288795f27e0e6abe264e345c57c6688b16a28cff0ff0b7384c29ee4a8264cf1ee37c6d15916e2555d04f8b31fe37cc30951be1b51b09b30a33d5d504511990e101bda938c6da2e4fc7b8519fe4a82dcdb1fe2e85a97b31a07e8c5615e91cd824590dca7a73421e708fb27e3fcb50c2a1e3dd8d2540ba4b8da0da1fe5a91b0fd2fa62952c08e207937c758a318212e62833d170cf2ccb51ee0314872dc598ff2d41b4e6baa2c628ccd2541fad68619ad38acc91b0fd1ee2dc4b96622630a7546691b79c870cf095734c29d558cec8b20bb10e2ccb50df22e6288d2a46a48b8f717d37c5eccf57611)
(br 126
(k 8 17 0x33254b7230cae90094120443c648c71be23610d4bcb395327a6f94b08d8d32966d92345c0f4af8591a5204a5a1e6186d86304bc730c64b90230eae8408631fc164ae8f22ba3096e1ee6a445d5d3047530a14b2463a83c83c87b13f0c4a168788793e4384ba2e2e84bca5b525b47536c07361436d0d1743f8ae87f1d4518c103ab521742c9b91e4b705486d0926d8bb0c28712a4df16e6498a1d90871763088b0f227e4b94b6143248b8db16e29645c36ccd0c24b825c6130cc4a1a09f83f89706d8a6164c709730d3d10f12e1ee3d99a0c31ccdf0f59921a1e48129413d31c8b8f7294918a993f282302b196e042c3fb5a5b8b3b66cc9890d995b664c4ada764d49020812b69e93f0c352d85045c70a825b8c52a4b5)
(k 9 20 0x314ff2fe0c53fc91b3a6246181e93aa85a7e528f713e45c5a8c32640fe7f86b17614f3fc8598e21c6786d9ee0cf0a268d990c71ee4a8255a528a62b3a18e18e1d41b4c536c5a8adafac4812e8798636c186639d616a7b932978bf8c68b5095141332634e8a5e2e8c90ea4b82549751431a514950399065fcaf96a3324f4a92042d44b90d13612a43463a5e332246664d4bb2409320b78973ac63a5e0e38c75bd2f21e332a2899714c315f15f15914a4089b50c50cc50c5a86a09bd04fc5a5431524089b665456740898e2b499153c25e3dd0d0f75b44359150c1692bed2b326f4c2a7ac495d2dc2be624ff22e2963ac8b90b1f6978254548450ea4b80ea4bb9a2be48d6d50c12f1c4149922de5f4db4c4117255431a5332a298616e30c16e4a88b8ff18a2e8754bd896e41b69f8c30c69a52546296d50d7f19904c9b62dcc52ba4d89787f92a1863696a614c10eb1452260d6164c52dc30c5a8a90972ec598a18ae8816a4ee8a51665bb120cf45c3148b92e2984686d12a0da234c50db18a2cc4386d8ff19e4b8b72b6c49460a994316728657cb7b3a5b86781ed9d36ca321c33c146cc9522ec638de96e648ba31a614ae8528951e91745eca194b774575ad66416e57e0111329650de95a4744ce9312da6a4de8b6baa574c2b1215226261457c8994b08b88636c899026159d2544fdad764710a518a2cc0c50bcb71c6618184b70b725c2dc28c9b0fe639920a52ba52ce333c30c67a2e4c82a4af8eb36c978879865f48b836c4d8ba5ec468c318a7f85145a8ae95f5ec3acc5254b73051b0c10a911a678a090f10e6185f4c318e4c836871132152439920ba5b85742da34ca192f11a618da0c21fc3687a4c83246d15916eae98210d2dc40b123a82285d059b1a07918638857cc710e3fd8d4346107933ac288137a34a2041a85d0f4314cd294df)
)
)
(br 102
(br 146
(k 8 19 0x53c8d95f36c6190b025e304c3146879becb8bf10f27e10f25d4b33c15b29e8792e7f8cb8fd21e6984fc36c518c352c57ca98c32726990f65cef0ef19e1b325e6f8b79dea58bf16934c3fd233cc37c7787eabe7083bc3bc6d90e4a86d1be2045483cd3f2968683ccdf14b2d277abac38678b490b0cf28c4bcbb18677aee0c32362ccdf10f19e6980c521dbd06190e358e11a633d0f36c8585f8b33fc0c321cdf19e2d4f359c12f19e3fd0f56cac8c893f1deaf8afaa619e4bcafa9e07fad2648f31c2a192331c12f10e37cb18b31726d8b49e633c33cb552c7f80a523c3d906304299b63bc59a1e1b62d2799a60fd1a65b4db48cf7)
(k 9 23 0xa08588e366450c7b92a2863fc7b834c6d8a56643255d3cc025b223681d664648a937d750b78ff17e37d4b2be5ec42c36c549be878f74e426c798c9095294c10324ec8890a24db3a48c26c45c9f92f18e23cf68f7136ce8da6e436c9199116427e45ccc862d9937c1c63bc6fb323eb3a8448104e5991396a47d2a6f28639171361743cdb908722e17443c6497d59c810b2b6816611cb38630b495b2de4fcd7bc665481664db4f459cc88590894f4aebaa0db26c36c708c92a417e2a4c911a36836d1717e1b63249b27aae836d9934a0d62ec5c9bb6a45f4649235b481194186718b10d49027093d2d45a41826e4871a72ce3d9b61b69182363bc9722e6d9232c4c501642e98e37c4f4f710f0c31e63bc971ee31c5f8448bb18a3dc798bf1c22c93627edc8b502166f8a648d9d0d995b18642d0f25e1ec8b8f74f481664a53f44fc26c38d3f3cc9e94b0518ff52c43c5996927a6f9590df4c43cd535d419245c7f8df5d43cc2f65a44d9e6ce8ba18651a860fe2a430e2e98a21e45c7f8cf186ba8f711e010ad2504df09279a5e2fa29e4bc37c43a966d852cdf1430f73026fad21e65197b32410e25c798c337c7b8e30c31c6a194a60858c5d9b60650a08aa7b92f18e6d82a9be6483dc5bca58df2b654c9e9666d8358919c6619022c421c398bb0c925c9786192331c166e588798625cdf05a54b163106a795336cf706fa961ac6189b17e48cf30bf24629659c6395f29e58cdb10f30ce32940d4a9643843ac631c589b60f31865a4a527e6f98a7e8678bb2fe314315430a08599b68b8c703310f1e635881294fd3850d)
)
(br 90
(k 7 15 0x2be528f729e34c61917061b0217e34d3931218e12f31c3acb496e294be93557c3ac8b8b326a2958b3f41251a67994325e7b81d437a4a27a494f30f346cc71b42dc7993d12f16e294fd15f4d47d38417e3dd3d2da3f43662549a9e63fc1ac4a8ff30c254b70f73f4e31d66083e92507b8d98c71b5250f722e518b72364bce114b1171e6718ba22e3854533c17d06d514cf16e75833d3512531cc49c23f4c5)
(br 98
(br 126
(k 9 22 0x14a0aa1ac10632e51a5e18c3792e4d8a08751323045286393e4385299758d0f063b729185d83049b10e332a09462940de3d97f0a628d2345cdb08b92309b24629ec28b21695050d36cb7052cdb14a37261cadb0a57cbba2e21a1b4294fa969614bba1e0bb43c51a46618136154c2a1e352a08bf05a30a4c9b606d1744bca9b0a528c342c06f86f86b0f64bb26418638730fe519630b49b930a264970a5a1a5290e6d8294c28c136cb713f48c29659c972462a4c33ec37c30c9184d8a304b1524784943c54ca794108b0419b62fc3a8da0ba4f8a942cdf25c12e2e96e6484fca09b627e50cc70db14a31c60a2e27e504b72460df136548c31461545b9927981b4b49b6324529770174589b6052b72a5a2e31c6d27e073174a9614ef04592f37c146648372afa8250ca994f37c9719915230cc29de25e5049faee0778b26d8df21a5b8a081066f8872c6a09532466d98e7581be57c8d9b630c36d171de4b8f303690d36c4c9823ac17e8b90f1d69187790f324d3)
(k 9 19 0x648a96f45646653f15f246a18da2ce61c7786b4e69b6324778eb15b5a41361626387536659cdb1c236a7e564a981b6a5b02664c4a9e2b2735395743bc1f66f8e19de21d4b5f408f3bc5b8955743691a2825bca5830c9106794624433c52a1e4586787b21e244a9097a8254ca586489f186878fb03d8a928c619fe4b87f87f98552c529432a6286aca2e14a19eac810625c5d27c529fe63825d412be43c3ecb48c112243c8993e5b9be0979be57492a9e3cc244878c12d218237c13d1730e978d18439f6928f352c33a264df14b2ba4c4b49e6a09b60d69e6624929834fc265412ea54c37d433ac30cae87f8c72fe4bc249436742c44ab1206d604ea95d296929c28681d515b28d4b0ff57c7d86749c94b25d0f2f62da27ca98fb31c6d10f2de52c0da494eaa96beb7a2b62b633d0d262ba83aa59d1730e53d4b2be5ec7d8c7574df0df1465ec5b8c719e2967f9e60c394f2eea58fb28c5bcc721e2de5f4a5b0a77831c6d3853515d1521b4ba852ca98234b7a969c9de282ba8dc9793522352f33c13935a5649a99e30c64975286779a625e31c8d96722e21e5044c87d8ef4e56d14f1172a64e4ef1f6ae9b609209c95b45c979463ac6d38545)
)
(br 126
(br 92
(k 7 13 0x23c56c59864a7e6f8ef0c90b12dceb0af96e3bc7b9c60fb3dac88a596905d07f2c5810f30fe2ec8b8b71868687d8c72be9a81e54b204df0a58ef1ee53c31c61b22c288138ca504b9ad26a574758ef1a9204c918214b3cc1988138c7d)
(br 96
(k 8 15 0x652a448cbe95f1b4c283d83d90e3727b84389b31c4f4a58090652a49a8ba16e21c6385a14b26c990a995f4f4dc83f95330ea58a98f991752c3fa7b5793ca435b90669a8cc8a596927ac08b794b2fa9ab0a13e0ba63830c0d90b185171b4a516325e2967b91714529635a194664c08dea9692a6a2f25b4488dadc8ea6d89186ccdb1e69f94b052ad209f90f7f45d5ad0da3eaf227e53da906d8c32a486adadc8a5b0a71824a5b48b8eab784b88d13ee98bf2be0e188d4d5253325b426a798c916e86b721de43c7b936614d3)
(k 9 20 0x6b4868da2ec56d5f45c7bafa0591bc4f8799662fc0eb184990fe57c8708113e3cc27e8689f37c7796e6486f817d1b4b49be50469a2e3ac8798628236c8798e0eb12e9e90d0409d60c71b44390d4bcb39be0f630e919771a63850f0c73bc0fe28a9f9ee1a625d0f2ccc905b49e90275827e868a20aa504d496d204309be25e5b4ef16929e5049f9350791224d85f48789ead3089027096e3a85a4b72ba4d452c8113f2821b4ae93531c1027589a8c23843ac7f04d908941204eb2b62d225e7594325c31c5ba465d86d03ccf73ac3cc3d85336c25d0f2ccc91f4c2843cb71be27c43c1e90214526aa98e310d236a098e07a31c3c845c638d61fc6f8da18e2ecc4a1a5f814f4d48681ac330ba3691e1f448c7f31c46c8702e98e5d86182fc9aa164b88737c18e37c4b8b336cf70c704b98e30cdf3cc1ee6f86d8c318e9a8593bc3dc0e2638d621c8d9c214f27e3dcdc8da0dac29d66494a1d626a6380f6d79b62dc798df0ba9bd10e1aa4a648a199926aa28650b71f627c8789f8a32b6504c712f1be1b67b8439e63bc37c7b8ec8c88da322b6b723081c2638db7b45916d13d074128868eb0caec936372764813247505f86f45c7b8810eb0eb3a6de86d0df084778e10b7164504813247191a5487b81be698c31b43e9b62945b89f917434294638f74d426a2943d0d31863684926c5141d4beb5a29422e3683d0eb30d0d0aadc8c4b0a08130a6183694614a7d8154810811663a98514a0c313e124c717e369d62ea1b44f84b8a50aa0eaae9853acf702943a98e30c5f8da2cc869e607d07a1d44b902574c284787f10e3dc5b8971e66f9de0830aa3889790d1ee5b42a8a310f21a368ea09f106638fa6d8878df16d21a48c2a89e90d16d2046d1d4d3324b1)
)
)
(k 9 21 0x79452cc2afa0da2548d0b72be10b4d4df0b73dc36ceb4f40da4f4bf07b21e5d86793d0aa244b70a9a1e639c20da5889a972037d351d6baa7a2342a99207b89127c2a4b717e33cc115d04c9469f95b2d21b41acdc93f15d2b6bd83fd1716e33d0f13d24a3dc2e8c916eb49826f8a185ec3690f2d22a8456740d350cc90a59ee45c6f8bf3cc6189a96e33cc138c37c3fc719ee6b49e9d60b717e3dc649820f727e54cc91fe22e61850d231f63fca589f8f7324f338c3fc799d61ee3fc57d2f24a1e64bcc936c27e54ce31a64092a0979432f612f3a2ccb3a388da21e5ecb49a515425e6f8f71c618e79871a864c92500a620d0f36c5b8a19fe45c2a68794b30c22cbb37c2ec4d49e94b36cf71431b654c5a54b0d67989195324a3cc3ed3f33c6247b8bf1e652c16e7d923296a19c613d37c799530c31bea19d66094a06d86d2863cc4a98e28c991a632a9286782a94327e16e4896937c2dc7d8bf27a7580b71754f2866f8eb031a9e5f92327a52ca50f31173726d92a609720c73cc5192f24a588638d302dc6b154c695d0da928810c71d61be27c798398912dc8bb9620419e31c55624a50d317628c488518eb4948d0bb17e324210a312557c3fc4095945c493850d)
)
)
)
)
)
(br 227
(br 110
(br 126
(k 9 19 0x2342a6b68ba1523ca2a45d0db1b53d20429e4fc599021b64fc8790b1be6482e96e4bb32754234368cc9c236d5d12f09f21e12f28643436956639b632a2de31cb338421645d3d29e43414c2884f3b218c25e1fc879694f4a090225e8687a16b1361655d184b713d2ce5ac0971bed98b74f4a5a1e16931cb387906d18d2f12f14342d1730c5a4ae86f4664c0852144868dadc8ae8df07a21e53c979b618c9b027a5b59913d574732d213cc712e3321864bda90c98976653d1a95740f56903517c29c5d1b48132411b302d68c30ce5746d27a5acc11d4c285181d42e98e07526c4c92e29c8b9b62ba18536c592dc1366f8b73240e6324db3ac21e6d8f2aba21629c5919202c83d04227d6d1be4345590b1741695243836ca592f146125ad30c06d6a425c4d8ba264db07542c264c31e410f22e4b91b36c43cd31be6698a13f04f42e98e1e85a1e44bb0a0ce1446186d89731212e618c209731c628b71e50d00fb1dd834731632165d86710b30c4bb329e8638970f61ee338df3343d21a1e4812941b32b64bc730992cc4d98e2ec07b9692ec9f94b19a54c85b6640840afa5ace114114129e85845c85a7a504812dc5044f8af88331ca591b1f60b71a56cd3d2968791730c42c0f437859384668c52a4b5)
(br 156
(k 9 15 0x1326390f1a52a64f4e31be3142ec5191314e31c2cc7f4bdab248d0f1c62be43d170ae86d1363146f16e6f9860b32345ac5d2b22dc1a62dc9909938cb505d0229be27c8719a30c1862649f234c533c2be26ccf11a254106236f38df174b707330c0369822d451af607911a369851466f9861d5254b71d4ff0548ba5745ac43cd32be2dc8982a4731fe3ac1c4ea94521c5d254668388791631362e88792f3acc50334c690e224c11761821fc6286d12e514991143e20716b4e692a165a50618c2de8b793f2be45c624cc98543c51aba0f73aab18b31b47536c1662ec3d9b61f603698e8794b564be86386192a21c164368ea6d833d1b31231cff28c2ba1e8389632d43e84f4a998e07b0fa21c5103f8e20dc591630b4b510f28c0f418e34c710b47925402a044950fa5496e7085a88d31a614615d519a19a794ce82dcb5312314c6b0a332635d516431a69431a34a2896e308358c30f430c9931c6286953d31a5d8cd254a5)
(br 96
(k 8 17 0x6e4d49d50c916e2b23245b8b337c4029e93f5ad5d07fa364c450cc30ae9b627a61b120ff3dcad8672346d0c4875cff1f638d436bc34a635432a619a6353f6e42dc670731866258504fd5d04329e61da531c21aa188d1862dd6914f6347fad618e25c5396b22e8d81927b8c31233fd4303fd432366495f2169f94b5ec14e0e62a5d51b40973dce69310afa869790f36c50c8d9fe07115238c5d9b69f9596345d2546a48d9430b68cea861928d88a21633aa185ba364a85b543071254976643522643a2ceab2b585ba36ae805d10e1a82d1c454c7d88a2343fd5b664a95140a653cdb14e37c36c5186d9f61fc37c8d3fc36c469d611b12e2e88d16e4d86f99a6284bc8b8ff12a618358992dcb5)
(br 196
(k 7 14 0x644b3a9e0ea991332d2819e559ee3143dceb58d4f2de9795d0439a52b6878ff04cabe54d2f4f457c16756cb334628c33ce346d3f0b48ff4bc2943fcc54fc2dc52a7a6f846c6f8a316a9f97b0a31863845286298d12f14a36c9575437cc699d3e2ccad216e45c2a428d6922e3fcf70f74020db22e4a8ff5a52f6940c71be6345a8fa978b791b60cb3abe1fe199254f70db1fe9fa462f6694af8519b35a53d09912316a695d564543)
(k 9 19 0xa797b13110221c4b8db4fc514fe97b3dca585499907b08a174c5030a1a6644094a1d4df03c94a57c628751931ad5fc6f97b1831b634c6f8c69a51a65ecf75bc665452bea196e0cf3dc858c398d2a63322a5452dc6646287537c18e6349508a0b78735a4cc9452dcb51be16a3689e9524085185a86d204290c6b5a6e4f49d116f6a53105bcfb2ec43c369be28ca598697832426c5189f3155d0c9302368ac9d96343154514b13f4f427ecd95f2fa22ea5b52055aba2d4d998d14b27e45c956a4f2bb204ab5252d4f09529636d1727ea0833cb70cf136648db64414a54cdb30644ca5b021be14a6189e99e18e13f204eb36c2dc6db2300a3630a5748b8ae86d31a17d6a54537d6b043440897192b79452c613112e7d91b1d604bade27cfb36c91a7e638988971927b8af96b09898e2045b8c542cdf14b28a8b80f4df30c58ca284b94b36c58d0b18700a861923145bc37d5f28a14e858c534a6382163992a0da3a94b18a5181ccb719e31c7b9172165aa5e4c85a4ae87f95f15636c67a7e8d89916e13233464d3f37c2046f96d56456448cac9693342a5bd075a5e066c0a648db4fc2de7f91746c4bcb595f22e322664b4ade34abd91b2dc19239869ade4c92aa184b8186a184b98a7f90f28c2d27f9170c91b687a3613e564549bea589782650d169665432b22be0f54108d92a12a12e308cf26413f264bd96950cad86fa9686b4a102de86f99a52816e2e8e21db36e64d672961be3fc5b4bdace146ad8cf1912ce36d3f46c14625cc596722e46c6f97b52cc883963891b322bb97b5a5436642dc6781288116e2ce5fd5937d5d5159d)
)
)
)
)
(br 102
(br 126
(k 9 21 0xa59bb0c906107446b520db1be074648dacc8298c97a42345917f13f22eb4829b3240822428b3a0df27219237d996750890203dcb35a451b3a369f11f450c28d9d2a6c88316cc902645e5037d4f27250c2c94654d6d0df1c221c36cca821c4b93f36d992053d0f321e45c918e310f0c121c18e43c978ba37c9f05a6d8e10878df324c308785d13e4bcdb1c63dc6e4708b91866f902868a985906f8f332470a1a1be9ebaa06fa1a3bc549e605710e13cdf1de2a41529f8ef1a6dc89b32430c798c948c0ae4d8868609366482e95d0c92a56b05a6d8b6861a1a1863249b0ce5ace105581113e6d92f0a91c27b842c9710e5a4b18f738c6a4324a595f4fc468b90c331ab49be1995b4ef2046513f21e34cad95f0ab2b62e8b48ef12e21adc8552c43226d94b0f31de575693160b4a964fc32a1adc99219c21e3bd691c203d29e1b6ad97543d992043bd6b0174c390e27e638a71433dcdb48d250971c229e7786701922e87b72cdb1c219c6f8304db1be19c970970c261a1a0db27e30c2a8c9182ce84f5b914b6a4e292560433a9f86503da7e50d2505124a1948d1631363043d8674f44f4b186516632491aa6cc8da0975a4d486704fca7a1e9299d05591b1864bc3da1e0f68b8f70ce9eb32408a99e50c0aa637c9f995435d52941824fc589e62ac0da6f812e8792f1e617f56d1726c5a56b174db04d89f09b31c588a717f45cdb48c0439b6878f35a4665530c33727794a628528e10638639c22c4664c338c979171a61c67b9022a4b5)
(k 9 21 0x70861cb137c46c9507f9460c914acc9e60ca574574c91526faea21e3dc026c468da2a455664aeab64fc186879171b631ca537c0ff6ec6f8db52cf34e411a648718f71b64a8468952a42a84687f0f638c6d895294c10a318613e2a4aea7a186978ef2a653c9f87f8df1753255f0ae95f29e4fcdf61c14630cef0a7943664ff5a443c14e5d8bb98677a9648c33c6f95f2165ac919a629643c21ca30ca8cf2fead95f0a54f49794f2864fca581e4c55a4df037ca921c4a8a5304db05a4a58f634cdb14b37c7f9ee2b6294a987fa7e4bc5dc9789797728c5753d2a6a58d30ff1b637cea95d57ce11971de1debd8b51992de30c779770c925c008a78d361c52c978c754d690b49ee31c69a4679a4a0648a5296a196d3041b633c5d1022cc618b485c969166a593d5d40da5a4db1fe0d343c4fd69324c10b490f3fd250b48a30f66d8cf3144c415462a4a156106618c5304a537c3dca08a30c552c50c628b497b52ca09be07bad24f8ab17e33c3dcc9162699e60c916630c52c9eaea294df052c549922c45faea5b4f308783332421cab1431523d8c315312e1744388a12e29c4392a1232be52d43294c138c0a5a824f4df2862a81469fa1e3cd253850d)
)
(br 90
(k 8 19 0x204618d30cf18631c6987fabe5f4d786194b1a657c08d9fe2de116b45287f8fb1864bc8b8cf2be31c6d4e41b4d29bd30a5a5894f40da62cc697d15357ccf0c084091b4e4cf4f47d07b94b3ec5d8c31531f67986796e19e3fd3d4d41f645cb721e1d62943ac8591757c9f90f2d26381665289b0fe5ac2a4b716429459a6a5f88b8bf29e43c5b95f34cfd0979e14f5453842c634c8794b38c7b871aa635e3dc08b8e65298e2545b846d0f30ce34f4061a7a1444c98e114e31ee27ccf09514b4d5450c312a75867a4a27a38cfd3046248d91705145d33ceb04d895494a29c23f4c5)
(br 98
(br 126
(k 9 17 0x3bc9f86d021c4c8a53ec5fd3f31c01e27cc70a325d0f25e1ad164868b6a9e5b82162196306e0a4a345c5a47d8d49932c66245a4c4bea7453f2a625e32eb499d352a59392fac289296718e45ca796d0972465a5ad0c722e72c618a194b22e3ac8734a3250d0bb0a30ef17628cc922e34e4396352c58cdd90b0f29cb0a2ea1e418948c614c11d64384387926c5d19254b7221a6143ed2f0b48b3aba504c71529f84fc873bc8bad66d857ceb27e45c041b0a1d41d1463acdb22e63820c971864fc9f0eb13627c61807f6147318622e4d9b65885103d83711718e4d9b627c5d16930ab58ce8f309710642cfb0fb2fe5a49fb0a5282b8758c321628c973246d0fb0eb12e30cae95b0795a54104f2b629430cb913e186b4a9614a3ad430649e69fa1a052c571d61e4870ca0b4489b630c12e2b8c3136194c92a4df10f1be10d1360df0871744ca96c295b36c3bcc925c06d17e6d8fb21e45c9f216264c10a789f45c87a461850ba324ef3acd3)
(k 9 21 0x2cea594f0988bab52d688d867ace53d99514c288988b8cf27e8d89f89fad2b5819e6da361f65a56b28c3acb70492364c8b1810eac8db33c5ba361a9174acad6264c116710f10f22e36b5233aaca722b215f65cc39772b659d4b0f8b12324b4aa61363ac5a4c91c2a78b58c93463326256314f2ce91a7e92aba1cd3124954f2962ea6649c93151422645c8795f2962be7d9be1825dc34ccf3bc37ce15753502725f5991b42ce60c5d19254b7a15416236baa1a617d246b789cb0e638a9a1e5ec37c87baa0ad9be304d68dab1a6a17d21e9c94119d6b46745f4ada6a505a9046cdf1de2e8a999d272878ce9f6cca8a6956d1d507a13f37c186a58cf27e77aba27213f37c6993e30434c60834c5194e778da0d33bc5951409b1722946d1de6f8be96b34c2c81b4a31222ece145c28c698e11824a820c3f856d5d3122b66193e3bcdf16f2721bebd9e69a91a0d2ade58c7fa864948792f0d2ad20618db28c494b956c6058518218625d6952c1e4b78ff07a24aa5a6a21e98852cff036ad252917031c5b9b67d91730498a860b4aba664d2b3a084294ea999265410f38bb1467fa7e6f819d264d6a8256458c51a7e4d4df33c0a30c143cdb1675ac8b88d11726243cc319e6f9a60a19415bcba98e52c1469f97b2b262428656c9f9591b4d2ad22de5a5412ea2f65a54b37c0fb53cad9412ea6f99e169296a791734cf3036c61861a4a2a4df1e634d4b2a61b63ec5b8c724634d4315d15d3324ca824fceb0c32ba2d252c125a52bace86387910f1b437c2a9c535a655d50c08db2b2a5aba928b493f2a650d893850d)
)
(br 126
(br 92
(k 7 17 0x3692521a20469ab62cc9f9be48c608ef1d613f37c7782a86d3acc906f8f74f41a9c61ee31c30cb481b5853bc30630d851f64f830c6d31c52cb304b99231c61a1a30a409be0c12161de61b0a0c72fd3d1027194a2165d4518b102a897434778b5a6a574758b48eb1ad3bc81324918c113529613f31d0b38c7d)
(br 96
(k 8 15 0xb68351ad1f4328a908d574c288787b0bb3dc1249708731c31c4b8a928a5749a8ba0548ef174fb2ba4d56b05a2de22e31c4387f26c991432a64f4d298d13d246cc8a792362450ca98a195b2a64f56911718e30d630c352d0d0ef01ac5d27c559ee31c6d2940891eeb68128918c4a7e5156d2ea764a926adc95d1d4db1633fa6142fc7784b8871de2fcdb1562dc7b06d1562dc5991a09914a2fd3f0a943d0b0a5a1e619c602a93e7989aa2e43c30c648f73bc1b61925156d1b49e96b13d3b2625351d4d3)
(br 88
(k 7 13 0xb48332698c31366d96b1b40e26d8b74342fa698df2b69a86386d0e31f6434368d621ac491b29413f5ac2949ea1a4d4c71f421a5f8d32342ec9e9251de1a65990d0aea7e5b436d0d0aa3a81a8c30e64f486837c5104a27a14c128be154751b409fb320d48126a2a8758fe0350de37c288f31de6381a9d6368fa07511a2a82a8511d63690d294c9)
(k 9 19 0x1666f8f70ce9891fc41ad627a22e43cc320405990b21a9790f2ec699c23bc1021b4ad8f64fc4f9be0812dc439d6648b691711726a6f859cdf0d345c879861d628c7d90f0869663acd32dc57c54d4f15b27e8785ba8263831d3f0f6092986409d608734c6d89b1d630c9708794f25e5acdb1ee3bc25c779be16e759b9184664ae83dc979b63844fcdf434b68aa1a766434e2a679b32c8891b020a1945146d6be2409d51cb1862ea40a1a2d23ac9a8bb8eb0a4288708eb2053d0db14f34c72c619be3bcb6ad6369923a8a58a79390ea2dc1a9574550daa093531c2d21bcf72ce24625e46cab1766384087b94e1cc46ca193f1325989b25c25c06d2acfb12e9f8878bb56cdf0c714e25c318b716679825d2532212e9f9352ee7787b84bcbb2cc6f93f09fa1a4d47f0c71b4e10b7092836c4f8b7664d48aa5d8750bb25c810da759923e98506f96e0df1548da9606d27a19c0b47123613d61589244434df2fc21ab48353121451cc42c388b71562ec4bc9b54c32a59cbf8a646ce343ca098e0438710fe3591b1866382fd3f0bf98e7544c87b43c97061b0a50425c61a1e3ecdf0730bb1be2a85d92e7b825cb48c337cf303992e31c31cc29774d42c9de05931c3d8711be70831d850ca0c7614328da7599252854c5193531c0571b5990db1be9a837a1ab32929921d606a42250481324650eb2b645c8789f840ab616ea098e27a21a6e59137a50425e3cc758ef26c591b904437a504c0a7a1b9302deada24a799d91de388174129750eb4f4a0b32409923a8b58810212b60e6758e106a1644f4a0902648e3234a9)
)
)
)
(br 134
(k 9 21 0x9f3dc5f9170fb0b75ac21c3e8710b71a63fc9190f1ac296a196b2ec5d14f13e4948782ec4b88113228cf70bb14631d2f1fea1887a6a18eaf9926d8a9836cf727e43c8b8b59fe2646198214f324ae96e14b13e6254326a799c61b62dc4c9d6028d69296609ee07f5a51707f873186368b48fb1061a626a41a1e13e2fc6242a95d3dc624ae8c317e8b8da16e599826f85b84096937c5a4f30f7053cc93dc5f93d1beb490f0ff1ee9f810e5dc3fcf76ed4352c5ad5d304e309299e50c718df07fa8637c9294f2dceb23434a10f37c33ceb1846649a9892ba4942123402e8aa19599372608c59914941e621c50c7990f16e389c64a9925484d4c7020cb49811c46d3aa694df0619be9783cc971763d81e63aaa198e2fe878aa2fe3aa9a8cca86369321be9284f5812961814c4619be0c337ccf15f10f20cdb0df2be604eb05506d8454c4a5b3a33ac286253f30e2d261d4b06b12a0b4bb22e8aaa781b4df24a50d6366448caf8ccac64f49f820cdf1ee31271a1e0bf9e51c62ab72b48539d6c0bda0b74c49a8664c0ad2a187faf62863121f62a9be3ad3f7540e2228638db1841be3cc610a213e18c8786da962aa7a0fb2be43c5f87f83352ce304890f2963886136c956944bc3ac0a49796e57c3b21ed634d54f16712336c978f70db3ac36cdf50d8d304a50254c71464c8d308d49407b879a966f8d316e2e8a5a7a2a848a6a0a58c317e368c737c2a67d92316952cdb29402507a114610fb24652c9936c95304b90f3146494b114127a10ea184f49f8bf37c34d430ff3cd8905647fbaa3cc550518d319c6d0cca96aea4a0e618e30ca30c72dc6986385993f2ce31cad9461463ac7b16e9292a1cb2dc31cf31be24a40843ccf18e2fd89294e1)
(k 6 11 0x1e506d1754d4c2afa1b63dc57c36d4b4d443c7b92a3ad3d15927a6344a91a19e31c52d7d03698b6648d0f69bd61463a7a7083dc3c88798e3696212a5c810f2d2cc8eb5d53d11a154c9)
)
)
)
)
)
)
(br 110
(br 126
(k 8 16 0xc91b6eb96b1020c315c32442c7090230d6b07f2dc62c3f93f36cbeb320c318e2b87f0b221e25ca97542345b87d5740fe6d86d89f31c12f216638518971b4c92cc2ba1365dc6d0711fcc70f728cab01646131c4b8a30f25b831c4b8a329697865cb391737d5b30c2cc53cb71be07f45c7b956698ec818e1fcdb1922f8c31b4c11d407b58c1d41685498e1522c8518f229c0a6bfa2e439b610d0b21e4871365b8f287927252cc30c316e2880ea979e521e618b705b8eb1b62e87521c4d99262825c3d15b61452ca09530db19218497063897184c331286819a2eca29530c74f45bb321e90d0f24094a08118b3be56d6b2fa7089fa462965f4b58c12b6618438c12dc16421cb72a4b5)
(br 96
(k 7 13 0x1748b9230eb24662c3183a8972cc62846d990ea62caf8c5312559fe10f046abe7f8438c542c9521a26cb708b88a21c5b84f92a2b628c4a8fb10f16e9e94b0b50daa18ea6182d222b320833ac3d8ff19a628a58611523149515d35218c858698b72ac2545d18a3a9b60368c22ec1b445664ae81c5b90ae8e2c28548b75ac951a537a2d6ae86d1d4c9)
(k 9 19 0x32e87887a2e262a793f17b27e5157f19715234cf715914a1d462b261132ec54c106c9b2e56caf94f37c53ca28e13dc504a2ade0b517661af64fc57d4b1992a63e2b497b29651a5e0d35a49f96f0c35ec6646287537c3da862be5742baaf95b46c30c6d8549fe33c31433c8591744c7b9be5bcbfa8a32e5bcbfab211b10e6f97f1d69f82548337633273d4552c3fc4fc52d6715217b30cc537c2d27f8f6a187f94b0cd18e2cc408c50558b31672ec234c314acc8c5514df4bc06722e42d6915f4fc8da8627eac94113f57464465cb693f0238955a4c8a862d6d7b3218346d5d2fea28384468fe12a1749705d1e4c515916b514a52dc15d43d6719e504ad8176cc8c9a2559c62a8a97806d152cc95d5acbfa8a6f829d2f1be59d4b28d9d027c3f94f322b495f2546d854a7a16a1521b652cff1761febeb4e63427e53d6b2fa18331c619fe3883fd3d15f50c57cef8a74fc44d4f2dd1b06d8ff59c254638b753ca307530a0f4ae86d1e53145482e8926fb1214b3fcef852cff21ebb8a598357c57c7f8bb59c3ec6789f92f19e45d6b2fa0c331c679fe3889e8250ea1845a834d8b2ee3fc6188714e0971a6308492ccb197f2542d42fe638bb0439c25a8971864a8ab33ad68a09636141f46bcef8ab1d40f42498a0c52ec8d5742d421c359892c62e88d2a4b71452b60c33fd770871662d6624ff5fc1fe31cdb0ff30d6706d07f9522ccb518a678d28b31fe33cf707b963254548db0b70ea598548c321d2f28c2d657cc48ba5640bacc9fe2dc2ac4f45188d30c698c516e3a866985071314a537d39)
)
)
(br 102
(k 9 22 0x2f620c46d5d1022863dc950878ff25e3dc6fb3217b21e6999928257d5d152ba8858ad8a92ba6f8f70bd9e628c5ecdf2c6a597d06194a5f45495d57d3908d0e31ee36c950a32a42a8879e92c61beaf94a608b48e298d3ea77d5d18209e1b6b49391693a26a46ccbba7e19236d4b272aeb3a0530cecebd23322c852c3dc8bad222e234778df6659d2041b35a4d49b91f460bca1ee03a16421cca9026d86fad69e8ad95f0b21b4a9ada7544f459c5053f2ee304af9231de25ca905dd993246648d1b42864fcb695309f84336d3d6648115f2d25f456c9f86d112305a90b589b3241566d9029eaba3285882cc812fa7096a25e18227e4385a4df1ecdb04388f36cab1690f34fc36d232c4c5016356c9f9b63cc144df4f407457d3d1022ee4fc5a55b50457c919414e59d1952a662b32529fa0ba4fc18a9f9e64f4a587990f12a1542d26fa9654d750550ff5d45a45993f37d430a994b5d44a94605485d15427cc514a6f8798df1527ba5e0c5087155690699be38d0f1461fe34c4d95f1be15337c7ba1e28cc906d98a38c4d94a608649170f30a510231c62ad245c22ead86b18a618b48f32cc3cd3f37c43ca794b0a790614f3ddbb22e54d6916f29654ca794318e919b614b29491831c8736c14a87986719fa21e52ca184f2da28c3cc4081c6638bb186878339d545ca98aa1172ee35881194fd3850d15b35e294bb93f25e23ca786e4db3f47b84f43fd6756c33cadaa61869794f37c4fcef0ef17b2f258d3f0539c23cc7b8ef33c59d5b0a31863cc28c798cf3bd7752c0ef3aabb9431faa5b2216b43c5accf34c15331d0f10f10f27ecb9be33c7f84fcd994f1fecb9e61fe29e4bcbf99736c679ee21643cd32eeb482d2879be15d3250b0ab12e0cc4f4c317618cff1a60cf5dc9f9deaf837253c9f97f32e878f318b13621cb19ee6d8ff48d25)
(br 90
(k 7 16 0x34c21e3ecbe94b1c4858b31ee14b604ac8d32be34a3ce6954b1a624aaf97d4e41b45a5856253d09c93f296678204978b733d3d1f418e529ad16e1d642c4fc61a1e5f46156929634c810b7102549fa10221e6381f4811864f4cf1662544e55b4d414b4f4bea72a29c20951fa0c322e22ca5a6a114a538c2543a84534cc10eb26a08795f2fa52d2528a708da3f4c5)
(br 98
(br 126
(k 8 20 0xbf42c294c30c32dc37c3f88b94648c2a8c98a593f614970290aa194c1069c872c612e368c143c14f0ca438b725c3d9be1852b652ca345c9b06b0b421a8793f34a5f4a592232e43c9186fab66188796f22e4fc1b4638c117613927e52cb18da3c8bebcac2858c6f96f504a98a996952d0d29425c45c5b93612e5290d2c4db0a517e0a325c43a1e0bf21d3f0b78c31364b8a70bb1462a50f1690d67d9be2dcc908d94b146438302c288b8db56d4b2825a4294648b74fcdf3cc324528b705194b53cdb22e14f296c28c162c619773bc186d39971410a7b4e4fd4b08748cdb0ef069cdb1162a4df25c5f97716e649d61863247797722e0f333a2ac4fa2e57c8589ca1e918869820c305936cef3acd3)
(k 9 17 0x2b6b396f37c608ef52c52cc4a9e1974bcb794f1995dcb3a8a1772cea594f49456418b1866face3bc62c87aeea58b7aa63025a47358953c0c73845c9b610f1d6678ba5ad3f0df21e18e10f33c619be5887d8639be296bd86fa1e11e778ba32418e9299d27256ce14d462c2b2bb87dace4fd1b0f78eb28d7f1132dc2fa3ec758ba1cd43c1e5412c470a720859f65a45d0cf52cc15155d06f8f3172b397b1d6564d688797d09f9b6918919ed57c6d0df2f61235bcbd87d8e158c6d4d40baea8aa058db95f4ce93535233ad69993ec6e4d4a1e5054534ab6832e59c8b09f16e48828c3f94e248c15740a333ca71b42ba4e4cf19d2ec6985b8871161b4eb09f1164e414a8b8da6f88584d8a31562fc758da254c151428c2c445c4f99e304ad9be1be3ecd3045d4b37c53c7791734cf34d48d0c10b3a1e4c4262b4898ade5754f1851823fc6195b1132a66a47face1b65d51752c52c8ba860d3aba6959d1725bc10a824fcdf0679692621b6609be698504c998e28c648ae8b797b146a5838a8213f3ed6937c2d25754f2ee5eca5898a2e699e614336c678a79412964fcf31410afa963ec3cd3f282d399737ceb1172de33c9f95d097a9656424935286ce832a2abaa06d52d5d49450d893850d)
)
(br 126
(br 92
(k 7 13 0x468a914617e10d25cdf06d1d63cc8d3240da2cc75845c75a96514a537cc318207f11621c3cc7937c408bf2466380da204df186529de17e1825289f8c742c1de2355f2ee619c61ee2fc6f8ef34c1690aa574fb10226a8581555d3ac2866f86316e7799245c7d)
(br 96
(k 7 14 0xea2be194a930a0750fa6394b1b4216878fb2965a421e0ca3d8ef21c979920ca1683e9171861863dc43ca92960869ab7221e694be9692ba4d56b10f05f4bc17c9f066558a59223a87b8c71632a656c9e9452fa52d3516911758c4386196352d0d294db13f0c71de7985b84394a6d86d88d10e3bcc338c4f44943cd3d077b3a4949e8e32353530a19245caf90f434d3)
(k 9 18 0xa596b09e8aa494810b315f0ae4582a89b2ec20ca332422e37cb31d60eb37c4bca31f634c8798627a4bc6d8598b71e45198e1be3ac5b84386d98629c9716d10c2dc5389e1ad5d4b489aa7a1deae96d04d8619955a4db1be868c216e0e237c7f06b0e236c972da2a9923a83ac8b1460612dc558869463a8ba0c22041d66491a328be8f70f714e6485f445d4b13e3ec8798618e28c4bd4f1ee2cc799770df30c778638f738430225cc71663dceb324751b45fc87838d3f29e0753722aa824d4c70832be43c5d87b16e3ec0da298971662c65d87f36c36c3d82ac8b0db25d3f2b62ecdf14f2b65dcef09b06645507a4b86b1164086d3acc91f44bcbf82fa1e23608711e26d531c62ed0f27a638798db16613d1d637c9118e3682507a1e48d97e10e1f45149788329e29ea992e1fc5d85d89b08325c1b64b86d98e619be11e12e2fc7b94b0da30cdf3bc0f41ec7b8712ec6f9c20971b41ee31c610c712e36b0a759925289c93f26a3ec1912da2e8710c21662a63ed99514350df4d4c901a8811de38475992328638b72be2ee4fc61a1e3ec4bc6f84b9de28a4bc799412b6194eb0ef0c716e3dc77ad625c5910f1de4d8435d937a088ba8e216d282cc9d9204c91d420430c2dc928653ac3bcb58b227a50481042648619c64695207172c8681e50d0d31869a8ea18e18e618da10d35a5749a98e3e88d02a86d25c5283e97628c0a51863688124ab49850f74fcdf03a8da36c469e629e1e650cdf1865dcef06d09275411a4083e8da5b4ea8aa0a20fe368f708125c518ea294c29d61660531be3f8a31d4d3324b1)
)
)
(k 8 17 0x30a1de4d47d11a0c32366f8b19ee3ad3d12a18e0da31c3c8fa166154c69d512a468afa7a70821e6387b1b4b10df1ee3acb91d537a2ea9e992097376372438b736c1f652c1acc48f73fcb58b70a5a1e9a9be2861fe48c5b95f4fc3ecaf9235742ee3dd4352ce30a794369453ca19535a4b189e9535743ad4b34c8d1a50df1e62a82d26fabe3dc5186d30427e304b49be92821c3dc7fa8623c5187f8c33cce325e49412e1b43fa864d4db254c905ecb4b3a754d29be3cc665251b61831532dcad854d2f57d310f71e638d350b78eb57ca9a7a12f57c79a7e1be5a4d28f31c63ad4b304a502959d0925d4f325e494b1046a4a1b41080ff1866fabe2dc635352942d23ac5f8fb37c3ac6788b8fe6991a6097233a4bc1fe325d51e60f46755d0da9286984fd0f3225bcaf95d0d352d2525437c2ec5b86f8bb72d25102624a53850d)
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

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2.result
